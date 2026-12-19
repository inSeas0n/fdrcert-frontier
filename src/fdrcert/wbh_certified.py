"""FD1 (arXiv:2611.33892): Certified Two-Branch Weighted Benjamini-Hochberg Verifier.

Exact zero-float rational verification of:
  - FD1a: Calibrated fallback blending q0 = (q - beta) / (1 - beta) and mixture risk <= q (Eq. 3.1, Thm. 4.7)
  - FD1b: Weight budget sum(w) = m, self-consistent step-up sum, and TV-Lipschitz margin (Lem. 3.1, Thm. 4.8)
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from fdrcert.ir import FD1aCert, FD1bCert
from fdrcert.rat_q import format_rat_q, sum_q
from fdrcert.receipts import (
    CODE_FD1A_UNCALIBRATED_FALLBACK,
    CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def mixture_risk_exact(c: Fraction, fw: Fraction, f0: Fraction) -> Fraction:
    """Exact two-branch mixture risk c * fw + (1 - c) * f0."""
    return c * fw + (Fraction(1, 1) - c) * f0


def calibrated_fallback_q0(q: Fraction, beta: Fraction) -> Fraction:
    """Compute exact calibrated fallback level q0 = (q - beta) / (1 - beta) (Eq. 3.1)."""
    if not (Fraction(0, 1) < beta < q < Fraction(1, 1)):
        raise FDRCertError(
            CODE_FD1A_UNCALIBRATED_FALLBACK,
            f"Calibration requires 0 < beta < q < 1, got beta={beta}, q={q}",
        )
    return (q - beta) / (Fraction(1, 1) - beta)


def verify_fd1a(cert: FD1aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD1aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = (
        zero <= cert.c <= one
        and zero <= cert.fw <= one
        and zero <= cert.f0 <= cert.q0
        and zero < cert.beta < cert.q < one
        and cert.q0 * (one - cert.beta) == cert.q - cert.beta
        and (cert.fw <= cert.q or cert.c <= cert.beta)
    )
    residual = cert.q - mixture_risk_exact(cert.c, cert.fw, cert.f0)
    return ok, residual


def certify_fd1a(cert: FD1aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD1aCert and emit a tamper-evident receipt (or raise if fail_closed=True)."""
    ok, residual = verify_fd1a(cert)
    code = None if ok else CODE_FD1A_UNCALIBRATED_FALLBACK
    receipt = build_receipt(
        pillar="FD1a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "mixture_risk": format_rat_q(mixture_risk_exact(cert.c, cert.fw, cert.f0)),
            "target_q": format_rat_q(cert.q),
            "calibrated_identity_holds": cert.q0 * (Fraction(1, 1) - cert.beta) == cert.q - cert.beta,
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD1A_UNCALIBRATED_FALLBACK,
            f"FD1a verification failed: residual={format_rat_q(residual)}",
        )
    return receipt


def verify_fd1b(cert: FD1bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD1bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    m_q = Fraction(cert.m, 1)
    k = len(cert.ratios)
    ok = (
        cert.m > 0
        and cert.alpha > zero
        and all(w >= zero for w in cert.ws)
        and sum_q(cert.ws) == m_q
        and all(m_q * r <= cert.alpha * Fraction(k, 1) for r in cert.ratios)
        and abs(cert.q0 - cert.qr) <= cert.delta
        and cert.qr <= cert.beta
    )
    residual = cert.alpha * Fraction(k * k, 1) - m_q * sum_q(cert.ratios)
    return ok, residual


def certify_fd1b(cert: FD1bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD1bCert and emit a tamper-evident receipt (or raise if fail_closed=True)."""
    ok, residual = verify_fd1b(cert)
    code = None if ok else CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL
    receipt = build_receipt(
        pillar="FD1b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "weight_sum": format_rat_q(sum_q(cert.ws)),
            "m": cert.m,
            "rejections_k": len(cert.ratios),
            "tv_upper_bound": format_rat_q(cert.beta + cert.delta),
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
            f"FD1b verification failed: weight_sum={format_rat_q(sum_q(cert.ws))}, m={cert.m}",
        )
    return receipt


def wbh_stepup_exact(
    p_values: Sequence[Fraction],
    weights: Sequence[Fraction],
    alpha: Fraction,
) -> tuple[int, list[int], list[Fraction]]:
    """Exact weighted Benjamini-Hochberg step-up selector verifying sum(weights) == m."""
    m = len(p_values)
    if m == 0 or len(weights) != m:
        raise FDRCertError(
            CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
            f"p_values ({m}) and weights ({len(weights)}) must be non-empty and equal length.",
        )
    zero = Fraction(0, 1)
    if alpha <= zero or any(w < zero for w in weights) or sum_q(weights) != Fraction(m, 1):
        raise FDRCertError(
            CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
            f"Invalid wBH weight budget: sum(w)={sum_q(weights)}, m={m}, alpha={alpha}",
        )
    scored: list[tuple[Fraction, int]] = []
    for idx, (p, w) in enumerate(zip(p_values, weights, strict=True)):
        if w > zero:
            scored.append((p / w, idx))
    scored.sort(key=lambda item: (item[0], item[1]))
    m_q = Fraction(m, 1)
    best_k = 0
    for rank, (ratio, _) in enumerate(scored, start=1):
        if m_q * ratio <= alpha * Fraction(rank, 1):
            best_k = rank
    selected_indices = [idx for _, idx in scored[:best_k]]
    selected_ratios = [ratio for ratio, _ in scored[:best_k]]
    return best_k, selected_indices, selected_ratios
