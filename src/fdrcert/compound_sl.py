"""FD2 (arXiv:2611.24555): Compound-p Support-Line Local FDR & Subset-Peeling Verifier.

Exact zero-float rational verification of:
  - FD2a: Compound e-value budget sum_{N0} e_i <= m and induced null CDF sum <= m*t (Prop. 2.2, 2.4)
  - FD2b: Support-Line (SL) slope optimality (Eq. 4), Thm. 3.4 subset-peeling tightening, Prop. 3.3 inflation
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from fdrcert.ir import FD2aCert, FD2bCert
from fdrcert.rat_q import format_rat_q, sum_q
from fdrcert.receipts import (
    CODE_FD2A_COMPOUND_E_BUDGET_BREACH,
    CODE_FD2B_SL_OR_BFDR_INFLATION,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def null_cdf_from_e(e: Fraction, t: Fraction) -> Fraction:
    """Induced null CDF F_0^{(i)}(t) = min(1, e_i * t)."""
    prod = e * t
    one = Fraction(1, 1)
    return prod if prod <= one else one


def sl_objective_exact(p: Fraction, alpha: Fraction, k: int, m: int) -> Fraction:
    """Support-Line objective m * P_(k) - alpha * k (cleared-denominator Eq. 4)."""
    return Fraction(m, 1) * p - alpha * Fraction(k, 1)


def compute_sl_rejection_exact(
    p_sorted: Sequence[Fraction],
    alpha: Fraction,
) -> tuple[int, Fraction]:
    """Exact Support-Line cutoff R_SL = max argmin_{k in 0..m} (m * P_(k) - alpha * k)."""
    m = len(p_sorted)
    best_r = 0
    best_obj = Fraction(0, 1)
    for k, p in enumerate(p_sorted, start=1):
        obj = sl_objective_exact(p, alpha, k, m)
        if obj <= best_obj:
            best_obj = obj
            best_r = k
    return best_r, best_obj


def peeled_bfdr_exact(alpha: Fraction, gamma: Fraction, b: int) -> Fraction:
    """Theorem 3.4 subset-peeled bFDR bound: b * alpha + alpha / (1 - gamma)."""
    one = Fraction(1, 1)
    if not (Fraction(0, 1) <= gamma < one):
        raise FDRCertError(
            CODE_FD2B_SL_OR_BFDR_INFLATION,
            f"Subset-peeling requires 0 <= gamma < 1, got {gamma}",
        )
    return Fraction(b, 1) * alpha + alpha / (one - gamma)


def prop33_inflation_exact(alpha: Fraction, k: int) -> Fraction:
    """Proposition 3.3 finite-sample inflation factor 1 - (1 - alpha)^k."""
    one = Fraction(1, 1)
    return one - (one - alpha) ** k


def verify_fd2a(cert: FD2aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD2aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    m_q = Fraction(cert.m, 1)
    ok = cert.m > 0 and zero <= cert.t <= one and all(e >= zero for e in cert.es) and sum_q(cert.es) <= m_q
    cdf_sum = sum_q([null_cdf_from_e(e, cert.t) for e in cert.es])
    residual = m_q * cert.t - cdf_sum
    return ok, residual


def certify_fd2a(cert: FD2aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD2aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd2a(cert)
    code = None if ok else CODE_FD2A_COMPOUND_E_BUDGET_BREACH
    receipt = build_receipt(
        pillar="FD2a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "compound_e_sum": format_rat_q(sum_q(cert.es)),
            "m": cert.m,
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD2A_COMPOUND_E_BUDGET_BREACH,
            f"FD2a compound-e budget breached: sum(e)={format_rat_q(sum_q(cert.es))}, m={cert.m}",
        )
    return receipt


def verify_fd2b(cert: FD2bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD2bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = (
        cert.m > 0
        and cert.r < cert.j
        and cert.b >= 1
        and zero < cert.alpha < one
        and zero <= cert.gamma < cert.gamma0 < one
        and sl_objective_exact(cert.pr, cert.alpha, cert.r, cert.m)
        < sl_objective_exact(cert.pj, cert.alpha, cert.j, cert.m)
        and Fraction(cert.b, 1) * (one - cert.gamma) * (one - cert.gamma0) < cert.gamma0 - cert.gamma
    )
    residual = Fraction(cert.m, 1) * (cert.pj - cert.pr) - cert.alpha * Fraction(cert.j - cert.r, 1)
    return ok, residual


def certify_fd2b(cert: FD2bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD2bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd2b(cert)
    code = None if ok else CODE_FD2B_SL_OR_BFDR_INFLATION
    details: dict[str, str | int] = {"r": cert.r, "j": cert.j, "b": cert.b}
    if cert.gamma < Fraction(1, 1) and cert.gamma0 < Fraction(1, 1):
        details["peeled_bfdr"] = format_rat_q(peeled_bfdr_exact(cert.alpha, cert.gamma, cert.b))
        details["unpeeled_bfdr"] = format_rat_q(cert.alpha / (Fraction(1, 1) - cert.gamma0))
    receipt = build_receipt(
        pillar="FD2b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD2B_SL_OR_BFDR_INFLATION,
            f"FD2b SL slope or subset-peeling bound failed: residual={format_rat_q(residual)}",
        )
    return receipt
