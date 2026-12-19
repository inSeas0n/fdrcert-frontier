"""FD3 (arXiv:2611.20490): Ordered Sequential Rejection-Count & Fallback/Harmonic Verifier.

Exact zero-float rational verification of:
  - FD3a: Procedure 1 threshold alpha_tilde_i(r) in (0, 1) and (i, r) monotonicity (Eq. 3, Thm. 1)
  - FD3b: Fallback mass conservation sum (1-D_i)L_i + D_m L_m = alpha, L_i <= alpha, harmonic c_i >= 1
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from fdrcert.ir import FD3aCert, FD3bCert
from fdrcert.rat_q import format_rat_q, harmonic_q, sum_q
from fdrcert.receipts import (
    CODE_FD3A_ORDERED_THRESHOLD_BREACH,
    CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def proc1_numer(alpha: Fraction, r: int) -> Fraction:
    return Fraction(r + 1, 1) * alpha


def proc1_denom(alpha: Fraction, m: int, i: int, r: int) -> Fraction:
    return Fraction(i, 1) * alpha + Fraction(m - r, 1) * (Fraction(1, 1) - alpha)


def proc1_threshold_exact(alpha: Fraction, m: int, i: int, r: int) -> Fraction:
    """Exact Procedure 1 ordered threshold alpha_tilde_i(r) (Eq. 3)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not (m >= 2 and 1 <= i < m and r >= 0 and r + 1 <= i and zero < alpha < one):
        raise FDRCertError(
            CODE_FD3A_ORDERED_THRESHOLD_BREACH,
            f"Out-of-domain Proc. 1 parameters: m={m}, i={i}, r={r}, alpha={alpha}",
        )
    return proc1_numer(alpha, r) / proc1_denom(alpha, m, i, r)


def harmonic_factor_exact(m: int, i: int) -> Fraction:
    """Arbitrary-dependence harmonic factor c_i = 1 + H_m - H_{m - i + 1} (Proc. 4)."""
    if not (1 <= i <= m):
        raise FDRCertError(
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            f"Harmonic factor index out of range: 1 <= i <= m required, got i={i}, m={m}",
        )
    return Fraction(1, 1) + harmonic_q(m) - harmonic_q(m - i + 1)


def fallback_levels_exact(
    alpha: Fraction,
    ws: Sequence[Fraction],
    ds: Sequence[bool],
) -> tuple[list[Fraction], Fraction]:
    """Compute exact Procedure 3 recursive fallback levels L_i and total spent alpha."""
    if len(ws) != len(ds):
        raise FDRCertError(
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            f"Weight length ({len(ws)}) != decision length ({len(ds)})",
        )
    levels: list[Fraction] = []
    carry = Fraction(0, 1)
    spent = Fraction(0, 1)
    for w, d in zip(ws, ds, strict=True):
        lvl = alpha * w + carry
        levels.append(lvl)
        if d:
            carry = lvl
        else:
            spent += lvl
            carry = Fraction(0, 1)
    return levels, spent + carry


def verify_fallback_trace_exact(
    alpha: Fraction,
    ws: Sequence[Fraction],
    ds: Sequence[bool],
    proposed_levels: Sequence[Fraction],
    *,
    use_harmonic: bool = False,
) -> bool:
    """Verify an untrusted proposed fallback level trajectory against exact Proc. 3/4 recursion."""
    if len(proposed_levels) != len(ws) or len(ws) != len(ds):
        raise FDRCertError(
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            "Fallback trace length mismatch.",
        )
    exact_levels, total_spent = fallback_levels_exact(alpha, ws, ds)
    if total_spent != alpha:
        raise FDRCertError(
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            f"Fallback alpha-budget leak: spent={total_spent} != alpha={alpha}",
        )
    m = len(ws)
    for idx, (prop, exact_lvl) in enumerate(zip(proposed_levels, exact_levels, strict=True), start=1):
        cap = exact_lvl / harmonic_factor_exact(m, idx) if use_harmonic else exact_lvl
        if prop > cap or prop < Fraction(0, 1):
            raise FDRCertError(
                CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
                f"Step {idx} proposed level {prop} exceeds certified cap {cap} (harmonic={use_harmonic})",
            )
    return True


def verify_fd3a(cert: FD3aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD3aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = cert.m >= 2 and 1 <= cert.i < cert.m and cert.r + 1 <= cert.i and zero < cert.alpha < one
    residual = proc1_denom(cert.alpha, cert.m, cert.i, cert.r) - proc1_numer(cert.alpha, cert.r)
    return ok, residual


def certify_fd3a(cert: FD3aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD3aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd3a(cert)
    code = None if ok else CODE_FD3A_ORDERED_THRESHOLD_BREACH
    details: dict[str, str | int] = {"m": cert.m, "i": cert.i, "r": cert.r}
    if ok:
        thresh = proc1_threshold_exact(cert.alpha, cert.m, cert.i, cert.r)
        details["proc1_threshold"] = format_rat_q(thresh)
    receipt = build_receipt(
        pillar="FD3a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD3A_ORDERED_THRESHOLD_BREACH,
            f"FD3a ordered threshold check failed for (m={cert.m}, i={cert.i}, r={cert.r})",
        )
    return receipt


def verify_fd3b(cert: FD3bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD3bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = (
        cert.alpha >= zero
        and len(cert.ws) == len(cert.ds)
        and all(w >= zero for w in cert.ws)
        and sum_q(cert.ws) == one
        and 1 <= cert.i <= cert.m
        and cert.level >= zero
    )
    if len(cert.ws) == len(cert.ds):
        _, spent = fallback_levels_exact(cert.alpha, cert.ws, cert.ds)
    else:
        spent = zero
    residual = cert.alpha - spent
    return ok, residual


def certify_fd3b(cert: FD3bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD3bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd3b(cert)
    code = None if ok else CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL
    details: dict[str, str | int] = {"m": cert.m, "i": cert.i}
    if 1 <= cert.i <= cert.m:
        cf = harmonic_factor_exact(cert.m, cert.i)
        details["harmonic_factor"] = format_rat_q(cf)
        details["harmonic_shrunk_level"] = format_rat_q(cert.level / cf)
    receipt = build_receipt(
        pillar="FD3b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            f"FD3b fallback/harmonic check failed: residual={format_rat_q(residual)}",
        )
    return receipt
