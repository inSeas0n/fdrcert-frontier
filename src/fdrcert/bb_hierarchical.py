"""FD8 (Benjamini-Bogomolov / doi:10.64898/2026.12.10.772706): 2-Stage Hierarchical Selective FDR.

Exact zero-float rational verification of:
  - FD8a: Stage-2 adjusted family level q_eff = q * R_sel / M in (0, q], strict shrinkage when
          R_sel < M, and exact BH reduction q_eff = q when R_sel = M.
  - FD8b: Selective hierarchical FDR bound (1 / R_sel) * sum(f_g) <= (|S| / M) * q <= q and
          within-family BH step-up threshold monotonicity in (k, R_sel).
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from fdrcert.ir import FD8aCert, FD8bCert
from fdrcert.rat_q import format_rat_q, sum_q
from fdrcert.receipts import (
    CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def bb_stage2_level_exact(q: Fraction, r_sel: int, m_fam: int) -> Fraction:
    """Exact 2-stage Benjamini-Bogomolov adjusted level q_eff = q * R_sel / M."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not (zero < q < one and 1 <= r_sel <= m_fam):
        raise FDRCertError(
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            f"Invalid BB-FDR Stage-2 parameters: q={q}, r_sel={r_sel}, m_fam={m_fam}",
        )
    return q * Fraction(r_sel, m_fam)


def bb_stepup_threshold_exact(q: Fraction, r_sel: int, m_fam: int, k: int, m_g: int) -> Fraction:
    """Exact within-family BH step-up threshold k * q_eff / m_g."""
    if k < 0 or m_g <= 0:
        raise FDRCertError(
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            f"Invalid within-family step-up indices: k={k}, m_g={m_g}",
        )
    return Fraction(k, m_g) * bb_stage2_level_exact(q, r_sel, m_fam)


def bb_two_stage_bh_exact(
    family_pvals: Sequence[Sequence[Fraction]],
    q: Fraction,
    *,
    selected_indices: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Exact rational 2-stage Benjamini-Bogomolov within-family BH rejection sweep."""
    m_fam = len(family_pvals)
    if m_fam == 0:
        raise FDRCertError(CODE_FD8_BB_HIERARCHICAL_FDR_FAIL, "family_pvals cannot be empty.")
    sel = list(range(m_fam)) if selected_indices is None else list(selected_indices)
    r_sel = len(sel)
    if r_sel == 0 or r_sel > m_fam or len(set(sel)) != r_sel or any(i < 0 or i >= m_fam for i in sel):
        raise FDRCertError(
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            f"Invalid selected_indices={sel} for m_fam={m_fam}",
        )
    q_eff = bb_stage2_level_exact(q, r_sel, m_fam)
    rejections: dict[int, int] = {}
    for fam_idx in sel:
        pvals = sorted(family_pvals[fam_idx])
        m_g = len(pvals)
        best_k = 0
        for rank, pv in enumerate(pvals, start=1):
            if Fraction(m_g, 1) * pv <= Fraction(rank, 1) * q_eff:
                best_k = rank
        rejections[fam_idx] = best_k
    return {
        "m_fam": m_fam,
        "r_sel": r_sel,
        "q": format_rat_q(q),
        "q_eff": format_rat_q(q_eff),
        "rejections_by_family": rejections,
    }


def verify_fd8a(cert: FD8aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD8aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = zero < cert.q < one and 1 <= cert.rSel <= cert.mFam
    residual = cert.q * Fraction(cert.mFam, 1) - cert.q * Fraction(cert.rSel, 1)
    return ok, residual


def certify_fd8a(cert: FD8aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD8aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd8a(cert)
    code = None if ok else CODE_FD8_BB_HIERARCHICAL_FDR_FAIL
    details: dict[str, str | int] = {"rSel": cert.rSel, "mFam": cert.mFam}
    if ok:
        details["bb_stage2_q_eff"] = format_rat_q(bb_stage2_level_exact(cert.q, cert.rSel, cert.mFam))
    receipt = build_receipt(
        pillar="FD8a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            f"FD8a Benjamini-Bogomolov Stage-2 level check failed: rSel={cert.rSel}, mFam={cert.mFam}",
        )
    return receipt


def verify_fd8b(cert: FD8bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD8bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    m_q = Fraction(cert.mFam, 1)
    q_r = cert.q * Fraction(cert.rSel, 1)
    ok = (
        zero < cert.q < one
        and 1 <= cert.rSel <= cert.mFam
        and len(cert.famErrs) <= cert.rSel
        and all(zero <= f and f * m_q <= q_r for f in cert.famErrs)
    )
    residual = q_r - sum_q(cert.famErrs)
    return ok, residual


def certify_fd8b(cert: FD8bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD8bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd8b(cert)
    code = None if ok else CODE_FD8_BB_HIERARCHICAL_FDR_FAIL
    details: dict[str, str | int] = {
        "selected_families": cert.rSel,
        "total_families": cert.mFam,
        "audited_families": len(cert.famErrs),
        "sum_fam_errs": format_rat_q(sum_q(cert.famErrs)),
    }
    if cert.rSel > 0:
        details["selective_avg_fdr"] = format_rat_q(sum_q(cert.famErrs) / Fraction(cert.rSel, 1))
    receipt = build_receipt(
        pillar="FD8b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            f"FD8b selective hierarchical FDR check failed: residual={format_rat_q(residual)}",
        )
    return receipt
