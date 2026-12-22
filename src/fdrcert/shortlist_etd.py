"""FD6 (doi:10.64898/2026.12.10.772706): Shortlist Trust (ETD@K) & Singleton-Rescue Pareto Verifier.

Exact zero-float rational verification of:
  - FD6a: Expected True Discoveries ETD@K = sum(ps[:k]) in [0, k], label-free Shortlist-FDR
          FDR@K = 1 - ETD@K / k in [0, 1], exact duality, and strict antitonicity.
  - FD6b: 2D Singleton-Rescue Pareto gate (ETD@K >= tau_etd or P_max >= tau_max) rescuing
          narrow-specificity singletons while abstaining on diffuse low-confidence noise.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from fdrcert.ir import FD6aCert, FD6bCert
from fdrcert.rat_q import format_rat_q, sum_q
from fdrcert.receipts import (
    CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def max_list_q(xs: Sequence[Fraction]) -> Fraction:
    """Exact maximum of a rational sequence matching Lean `FD6.maxListQ`."""
    if not xs:
        return Fraction(0, 1)
    best = xs[0]
    for x in xs[1:]:
        if x > best:
            best = x
    return best


def etd_at_k_exact(ps: Sequence[Fraction], k: int) -> Fraction:
    """Exact Expected True Discoveries ETD@k = sum(ps[:k])."""
    if k < 0:
        raise FDRCertError(
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            f"Shortlist size k must be non-negative, got {k}",
        )
    return sum_q(ps[:k])


def shortlist_fdr_exact(ps: Sequence[Fraction], k: int) -> Fraction:
    """Exact label-free Shortlist-FDR = 1 - ETD@k / k for k > 0."""
    if k <= 0:
        raise FDRCertError(
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            f"Shortlist size k must be strictly positive, got {k}",
        )
    return Fraction(1, 1) - etd_at_k_exact(ps, k) / Fraction(k, 1)


def singleton_rescue_gate_exact(
    ps: Sequence[Fraction],
    k: int,
    tau_etd: Fraction,
    tau_max: Fraction,
) -> bool:
    """2D Singleton-Rescue Pareto gate: retain iff ETD@k >= tau_etd or max(ps[:k]) >= tau_max."""
    top_k = ps[:k]
    return sum_q(top_k) >= tau_etd or max_list_q(top_k) >= tau_max


def verify_fd6a(cert: FD6aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD6aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = cert.k > 0 and all(zero <= p <= one for p in cert.ps)
    residual = Fraction(cert.k, 1) - etd_at_k_exact(cert.ps, cert.k)
    return ok, residual


def certify_fd6a(cert: FD6aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD6aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd6a(cert)
    code = None if ok else CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL
    etd = etd_at_k_exact(cert.ps, cert.k)
    details: dict[str, str | int] = {
        "k": cert.k,
        "etd_at_k": format_rat_q(etd),
    }
    if cert.k > 0:
        details["shortlist_fdr"] = format_rat_q(Fraction(1, 1) - etd / Fraction(cert.k, 1))
    receipt = build_receipt(
        pillar="FD6a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            f"FD6a shortlist ETD@K check failed: k={cert.k}, residual={format_rat_q(residual)}",
        )
    return receipt


def verify_fd6b(cert: FD6bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD6bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    top_k = cert.ps[: cert.k]
    etd = sum_q(top_k)
    p_max = max_list_q(top_k)
    gate = (etd >= cert.tauEtd) or (p_max >= cert.tauMax)
    ok = (
        cert.k > 0
        and zero < cert.tauMax <= cert.tauEtd <= Fraction(cert.k, 1)
        and all(zero <= p <= one for p in cert.ps)
        and gate == cert.expectedRetain
    )
    residual = max(etd - cert.tauEtd, p_max - cert.tauMax)
    return ok, residual


def certify_fd6b(cert: FD6bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD6bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd6b(cert)
    code = None if ok else CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL
    top_k = cert.ps[: cert.k]
    etd = sum_q(top_k)
    p_max = max_list_q(top_k)
    gate = (etd >= cert.tauEtd) or (p_max >= cert.tauMax)
    rescued = (etd < cert.tauEtd) and (p_max >= cert.tauMax)
    receipt = build_receipt(
        pillar="FD6b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "etd_at_k": format_rat_q(etd),
            "p_max": format_rat_q(p_max),
            "gate_retain": gate,
            "rescued_singleton": rescued,
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            f"FD6b Singleton-Rescue Pareto check failed: gate={gate}, expected={cert.expectedRetain}",
        )
    return receipt
