"""FD7 (doi:10.64898/2026.12.10.772706): Bayes Prior-Odds Transport, Binomial Thinning & Soft Rerank.

Exact zero-float rational verification of:
  - FD7a: Exact Bayes prior-odds shift p' = (p * r) / (p * r + (1 - p)), strict rank preservation,
          identity at r = 1, and binomial-thinning expected rank E[r'] = 1 + (K'-1)*(r-1)/(K-1).
  - FD7b: Bounded soft additive logit reranking psi' = psi + delta with |delta| <= B, bounded
          pairwise margin perturbation <= 2*B, and exact mechanistic null invariance (delta = 0).
"""

from __future__ import annotations

from fractions import Fraction

from fdrcert.ir import FD7aCert, FD7bCert
from fdrcert.rat_q import format_rat_q
from fdrcert.receipts import (
    CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def prior_odds_ratio_exact(pi_val: Fraction, pi_tgt: Fraction) -> Fraction:
    """Exact Bayes prior-odds multiplier r = (pi_tgt * (1 - pi_val)) / (pi_val * (1 - pi_tgt))."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not (zero < pi_val < one and zero < pi_tgt < one):
        raise FDRCertError(
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            f"Priors must lie strictly in (0, 1), got pi_val={pi_val}, pi_tgt={pi_tgt}",
        )
    return (pi_tgt * (one - pi_val)) / (pi_val * (one - pi_tgt))


def prior_odds_shift_exact(p: Fraction, r: Fraction) -> Fraction:
    """Exact Bayes prior-odds probability transport p' = (p * r) / (p * r + (1 - p))."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not (zero <= p <= one and r > zero):
        raise FDRCertError(
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            f"Invalid prior-odds shift arguments: p={p}, r={r}",
        )
    pr = p * r
    return pr / (pr + (one - p))


def thinned_rank_exact(rank: int, k_src: int, k_tgt: int) -> Fraction:
    """Exact binomial-thinning expected rank 1 + (K' - 1) * (rank - 1) / (K - 1)."""
    if not (k_src > 1 and 1 <= k_tgt <= k_src and 1 <= rank <= k_src):
        raise FDRCertError(
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            f"Invalid thinning parameters: rank={rank}, k_src={k_src}, k_tgt={k_tgt}",
        )
    return Fraction(1, 1) + Fraction((k_tgt - 1) * (rank - 1), k_src - 1)


def soft_rerank_exact(
    base: Fraction,
    delta: Fraction,
    *,
    max_abs_delta: Fraction | None = None,
) -> Fraction:
    """Exact non-elimination soft additive logit reranking with optional symmetric clamping."""
    if max_abs_delta is not None:
        if max_abs_delta < Fraction(0, 1):
            raise FDRCertError(
                CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
                f"max_abs_delta must be non-negative, got {max_abs_delta}",
            )
        clamped = max(-max_abs_delta, min(max_abs_delta, delta))
        return base + clamped
    return base + delta


def verify_fd7a(cert: FD7aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD7aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = (
        zero <= cert.p1 <= one
        and zero <= cert.p2 <= one
        and cert.p1 < cert.p2
        and cert.r > zero
        and cert.kSrc > 1
        and 1 <= cert.kTgt <= cert.kSrc
        and 1 <= cert.rank <= cert.kSrc
    )
    den1 = cert.p1 * cert.r + (one - cert.p1)
    den2 = cert.p2 * cert.r + (one - cert.p2)
    residual = (cert.p2 * cert.r) * den1 - (cert.p1 * cert.r) * den2
    return ok, residual


def certify_fd7a(cert: FD7aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD7aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd7a(cert)
    code = None if ok else CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL
    details: dict[str, str | int] = {"kSrc": cert.kSrc, "kTgt": cert.kTgt, "rank": cert.rank}
    if ok:
        details["shifted_p1"] = format_rat_q(prior_odds_shift_exact(cert.p1, cert.r))
        details["shifted_p2"] = format_rat_q(prior_odds_shift_exact(cert.p2, cert.r))
        details["thinned_rank"] = format_rat_q(thinned_rank_exact(cert.rank, cert.kSrc, cert.kTgt))
    receipt = build_receipt(
        pillar="FD7a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            f"FD7a prior-odds / binomial-thinning check failed: residual={format_rat_q(residual)}",
        )
    return receipt


def verify_fd7b(cert: FD7bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD7bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    ok = cert.bound >= zero and abs(cert.d1) <= cert.bound and abs(cert.d2) <= cert.bound
    shifted_margin = (cert.b1 + cert.d1) - (cert.b2 + cert.d2)
    base_margin = cert.b1 - cert.b2
    residual = Fraction(2, 1) * cert.bound - abs(shifted_margin - base_margin)
    return ok, residual


def certify_fd7b(cert: FD7bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD7bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd7b(cert)
    code = None if ok else CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL
    receipt = build_receipt(
        pillar="FD7b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "reranked_1": format_rat_q(cert.b1 + cert.d1),
            "reranked_2": format_rat_q(cert.b2 + cert.d2),
            "margin_headroom": format_rat_q(residual),
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            f"FD7b bounded soft-rerank check failed: residual={format_rat_q(residual)}",
        )
    return receipt
