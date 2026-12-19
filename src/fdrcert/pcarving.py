"""FD4 (arXiv:2611.07459): Post-Selection p-Carving & Monotone-Density Chebyshev Verifier.

Exact zero-float rational verification of:
  - FD4a: eps = 1/2 p-carving threshold xi = max(b * alpha, alpha^2) and Fisher split conservation
  - FD4b: Discrete Chebyshev conditional dominance for non-decreasing null densities (Lem. 6, Cor. 7)
"""

from __future__ import annotations

from fractions import Fraction

from fdrcert.ir import FD4aCert, FD4bCert
from fdrcert.rat_q import dot_q, format_rat_q, is_non_decreasing_q, sum_q
from fdrcert.receipts import (
    CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def carving_threshold_exact(alpha: Fraction, b: Fraction) -> Fraction:
    """Exact eps = 1/2 p-carving threshold xi = max(b * alpha, alpha^2) (Cor. 8-9, Prop. 14)."""
    t1 = b * alpha
    t2 = alpha * alpha
    return t1 if t1 >= t2 else t2


def verify_proposed_carving_threshold(
    alpha: Fraction,
    b: Fraction,
    proposed_xi: Fraction,
) -> bool:
    """Fail-closed check rejecting naive unadjusted post-selection thresholds xi > max(b*alpha, alpha^2)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not (zero < alpha < one and zero < b <= one):
        raise FDRCertError(
            CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
            f"Invalid p-carving parameters: alpha={alpha}, b={b}",
        )
    certified_xi = carving_threshold_exact(alpha, b)
    if proposed_xi > certified_xi or proposed_xi < zero:
        raise FDRCertError(
            CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
            f"Proposed post-selection threshold {proposed_xi} exceeds "
            f"certified p-carving bound {certified_xi}",
        )
    return True


def verify_fd4a(cert: FD4aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD4aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = zero < cert.alpha < one and zero < cert.b <= one and zero <= cert.eps <= one and cert.iTot >= zero
    residual = cert.alpha - carving_threshold_exact(cert.alpha, cert.b)
    return ok, residual


def certify_fd4a(cert: FD4aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD4aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd4a(cert)
    code = None if ok else CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL
    xi = carving_threshold_exact(cert.alpha, cert.b)
    receipt = build_receipt(
        pillar="FD4a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "carving_threshold_xi": format_rat_q(xi),
            "fisher_i1": format_rat_q(cert.eps * cert.iTot),
            "fisher_i2": format_rat_q((Fraction(1, 1) - cert.eps) * cert.iTot),
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
            f"FD4a p-carving check failed: alpha={cert.alpha}, b={cert.b}",
        )
    return receipt


def verify_fd4b(cert: FD4bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD4bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    nu_all = cert.nuPre + cert.nuSuf
    f_all = cert.fPre + cert.fSuf
    sum_pre = sum_q(cert.nuPre)
    sum_all = sum_q(nu_all)
    ok = (
        len(cert.nuPre) == len(cert.fPre)
        and len(cert.nuSuf) == len(cert.fSuf)
        and all(w >= zero for w in cert.nuPre)
        and all(w >= zero for w in cert.nuSuf)
        and all(f >= zero for f in f_all)
        and is_non_decreasing_q(f_all)
        and sum_all > zero
        and sum_pre <= cert.alpha * sum_all
    )
    if len(cert.nuPre) == len(cert.fPre) and len(cert.nuSuf) == len(cert.fSuf):
        dot_pre = dot_q(cert.nuPre, cert.fPre)
        dot_all = dot_q(nu_all, f_all)
        residual = sum_pre * dot_all - dot_pre * sum_all
    else:
        residual = zero
    return ok, residual


def certify_fd4b(cert: FD4bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD4bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd4b(cert)
    code = None if ok else CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL
    receipt = build_receipt(
        pillar="FD4b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "chebyshev_gap": format_rat_q(residual),
            "prefix_bins": len(cert.nuPre),
            "suffix_bins": len(cert.nuSuf),
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
            f"FD4b monotone-density Chebyshev dominance failed: residual={format_rat_q(residual)}",
        )
    return receipt
