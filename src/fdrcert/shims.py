"""Law 5A1 drop-in decision shims and zero-trust solver enforcement for FDRCert v1.1.0.

Wraps untrusted proposal callables across all 8 pillars (`@certify_wbh`, `@certify_compound_sl`,
`@certify_ordered_fallback`, `@certify_pcarving`, `@certify_tv_ripr`, `@certify_shortlist_etd`,
`@certify_prior_odds_rerank`, `@certify_bb_hierarchical`) so invalid proposals fail closed with
`FDRCertError` and certified calls attach a tamper-evident `FDRCertReceipt`.
"""

from __future__ import annotations

from collections.abc import Callable
from functools import wraps
from typing import Any, cast

import z3

from fdrcert.bb_hierarchical import certify_fd8a, certify_fd8b
from fdrcert.compound_sl import certify_fd2a, certify_fd2b
from fdrcert.ir import (
    FD1aCert,
    FD1bCert,
    FD2aCert,
    FD2bCert,
    FD3aCert,
    FD3bCert,
    FD4aCert,
    FD4bCert,
    FD5aCert,
    FD5bCert,
    FD6aCert,
    FD6bCert,
    FD7aCert,
    FD7bCert,
    FD8aCert,
    FD8bCert,
    IRSchemaError,
    parse_pillar_payload,
)
from fdrcert.ordered_fallback import certify_fd3a, certify_fd3b
from fdrcert.pcarving import certify_fd4a, certify_fd4b
from fdrcert.prior_odds_rerank import certify_fd7a, certify_fd7b
from fdrcert.rat_q import RatQError
from fdrcert.receipts import (
    CODE_SCHEMA_OR_INTEGRITY_FAIL,
    CODE_SOLVER_ZERO_TRUST_VETO,
    FDRCertError,
    FDRCertReceipt,
)
from fdrcert.shortlist_etd import certify_fd6a, certify_fd6b
from fdrcert.tv_ripr import certify_fd5a, certify_fd5b
from fdrcert.wbh_certified import certify_fd1a, certify_fd1b


def enforce_z3_zero_trust(status: Any, *, context: str = "z3_check") -> None:
    """Fail-closed zero-trust gate: reject z3.unknown or non-unsat solver statuses."""
    if status == z3.unknown or str(status).lower() == "unknown":
        raise FDRCertError(
            CODE_SOLVER_ZERO_TRUST_VETO,
            f"Zero-trust veto on {context}: solver returned unknown.",
        )
    if status != z3.unsat and str(status).lower() != "unsat":
        raise FDRCertError(
            CODE_SOLVER_ZERO_TRUST_VETO,
            f"Zero-trust veto on {context}: expected unsat, got {status!r}.",
        )


def certify_payload(
    pillar: str,
    payload: dict[str, Any] | Any,
    *,
    fail_closed: bool = False,
) -> FDRCertReceipt:
    """Unified fail-closed certification dispatcher across all 16 sub-pillars (`FD1a`-`FD8b`)."""
    try:
        cert = parse_pillar_payload(pillar, payload) if isinstance(payload, dict) else payload
    except (IRSchemaError, RatQError) as exc:
        if fail_closed:
            raise FDRCertError(CODE_SCHEMA_OR_INTEGRITY_FAIL, str(exc)) from exc
        raise FDRCertError(CODE_SCHEMA_OR_INTEGRITY_FAIL, str(exc)) from exc

    if isinstance(cert, FD1aCert):
        return certify_fd1a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD1bCert):
        return certify_fd1b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD2aCert):
        return certify_fd2a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD2bCert):
        return certify_fd2b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD3aCert):
        return certify_fd3a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD3bCert):
        return certify_fd3b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD4aCert):
        return certify_fd4a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD4bCert):
        return certify_fd4b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD5aCert):
        return certify_fd5a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD5bCert):
        return certify_fd5b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD6aCert):
        return certify_fd6a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD6bCert):
        return certify_fd6b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD7aCert):
        return certify_fd7a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD7bCert):
        return certify_fd7b(cert, fail_closed=fail_closed)
    if isinstance(cert, FD8aCert):
        return certify_fd8a(cert, fail_closed=fail_closed)
    if isinstance(cert, FD8bCert):
        return certify_fd8b(cert, fail_closed=fail_closed)
    raise FDRCertError(
        CODE_SCHEMA_OR_INTEGRITY_FAIL,
        f"Unsupported certificate payload type: {type(cert).__name__}",
    )


def _make_shim(default_pillar: str) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        @wraps(fn)
        def wrapper(*args: Any, **kwargs: Any) -> Any:
            proposal = fn(*args, **kwargs)
            if isinstance(proposal, float):
                raise FDRCertError(
                    CODE_SOLVER_ZERO_TRUST_VETO,
                    "Uncertified raw float proposal vetoed at Law 5A1 shim boundary.",
                )
            pillar = default_pillar
            payload = proposal
            if isinstance(proposal, dict) and "pillar" in proposal and "inputs" in proposal:
                pillar = str(proposal["pillar"])
                payload = proposal["inputs"]
            receipt = certify_payload(pillar, payload, fail_closed=True)
            cast(Any, wrapper).last_receipt = receipt
            return {"proposal": proposal, "receipt": receipt}

        cast(Any, wrapper).last_receipt = None
        return wrapper

    return decorator


def certify_wbh(pillar: str = "FD1a") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD1 certified weighted-BH (`FD1a` or `FD1b`)."""
    if pillar not in {"FD1a", "FD1b"}:
        raise ValueError(f"certify_wbh requires pillar in {{'FD1a', 'FD1b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_compound_sl(pillar: str = "FD2a") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD2 compound-p Support-Line (`FD2a` or `FD2b`)."""
    if pillar not in {"FD2a", "FD2b"}:
        raise ValueError(f"certify_compound_sl requires pillar in {{'FD2a', 'FD2b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_ordered_fallback(pillar: str = "FD3b") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD3 ordered sequential testing (`FD3a` or `FD3b`)."""
    if pillar not in {"FD3a", "FD3b"}:
        raise ValueError(f"certify_ordered_fallback requires pillar in {{'FD3a', 'FD3b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_pcarving(pillar: str = "FD4a") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD4 post-selection p-carving (`FD4a` or `FD4b`)."""
    if pillar not in {"FD4a", "FD4b"}:
        raise ValueError(f"certify_pcarving requires pillar in {{'FD4a', 'FD4b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_tv_ripr(pillar: str = "FD5a") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD5 TV-ball composite-null RIPr (`FD5a` or `FD5b`)."""
    if pillar not in {"FD5a", "FD5b"}:
        raise ValueError(f"certify_tv_ripr requires pillar in {{'FD5a', 'FD5b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_shortlist_etd(pillar: str = "FD6b") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD6 Shortlist ETD@K & Singleton-Rescue (`FD6a` or `FD6b`)."""
    if pillar not in {"FD6a", "FD6b"}:
        raise ValueError(f"certify_shortlist_etd requires pillar in {{'FD6a', 'FD6b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_prior_odds_rerank(pillar: str = "FD7a") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD7 Bayes prior-odds & soft reranking (`FD7a` or `FD7b`)."""
    if pillar not in {"FD7a", "FD7b"}:
        raise ValueError(f"certify_prior_odds_rerank requires pillar in {{'FD7a', 'FD7b'}}, got {pillar!r}")
    return _make_shim(pillar)


def certify_bb_hierarchical(pillar: str = "FD8b") -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Law 5A1 drop-in decision shim for FD8 2-stage Benjamini-Bogomolov FDR (`FD8a` or `FD8b`)."""
    if pillar not in {"FD8a", "FD8b"}:
        raise ValueError(f"certify_bb_hierarchical requires pillar in {{'FD8a', 'FD8b'}}, got {pillar!r}")
    return _make_shim(pillar)
