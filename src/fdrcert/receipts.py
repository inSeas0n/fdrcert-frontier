"""Fail-closed SHA-256 `FDRCertReceipt` schema, analytic-bridge quarantine, and tamper guards."""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from fdrcert.ir import canonical_json
from fdrcert.rat_q import format_rat_q

# Canonical fail-closed red-team rejection codes (ATK-01 .. ATK-14)
CODE_FD1A_UNCALIBRATED_FALLBACK = "FD1A_UNCALIBRATED_FALLBACK"
CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL = "FD1B_WEIGHT_BUDGET_OR_TV_FAIL"
CODE_FD2A_COMPOUND_E_BUDGET_BREACH = "FD2A_COMPOUND_E_BUDGET_BREACH"
CODE_FD2B_SL_OR_BFDR_INFLATION = "FD2B_SL_OR_BFDR_INFLATION"
CODE_FD3A_ORDERED_THRESHOLD_BREACH = "FD3A_ORDERED_THRESHOLD_BREACH"
CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL = "FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL"
CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL = "FD4_PCARVING_OR_CHEBYSHEV_FAIL"
CODE_FD5_TV_RIPR_KKT_FAIL = "FD5_TV_RIPR_KKT_FAIL"
CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL = "FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL"
CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL = "FD7_PRIOR_ODDS_OR_RERANK_FAIL"
CODE_FD8_BB_HIERARCHICAL_FDR_FAIL = "FD8_BB_HIERARCHICAL_FDR_FAIL"
CODE_SOLVER_ZERO_TRUST_VETO = "SOLVER_ZERO_TRUST_VETO"
CODE_SCHEMA_OR_INTEGRITY_FAIL = "SCHEMA_OR_INTEGRITY_FAIL"

KERNEL_THEOREMS_BY_PILLAR: dict[str, tuple[str, ...]] = {
    "FD1a": (
        "FDRCert.FD1.fd1a_calibration_identity",
        "FDRCert.FD1.fd1a_certified_two_branch_fdr",
        "FDRCert.Checkers.verifyFD1a_sound",
    ),
    "FD1b": (
        "FDRCert.FD1.fd1b_self_consistent_weighted_sum",
        "FDRCert.FD1.fd1b_tv_boundary_margin",
        "FDRCert.Checkers.verifyFD1b_sound",
    ),
    "FD2a": (
        "FDRCert.FD2.fd2a_compound_e_cdf_sum_le_mt",
        "FDRCert.FD2.fd2a_complementary_mass_nonneg",
        "FDRCert.Checkers.verifyFD2a_sound",
    ),
    "FD2b": (
        "FDRCert.FD2.fd2b_sl_slope_optimality",
        "FDRCert.FD2.fd2b_subset_peeling_tightens",
        "FDRCert.Checkers.verifyFD2b_sound",
    ),
    "FD3a": (
        "FDRCert.FD3.fd3a_proc1_strict_pos",
        "FDRCert.FD3.fd3a_proc1_strict_lt_one",
        "FDRCert.FD3.fd3a_proc1_decreasing_in_pos",
        "FDRCert.FD3.fd3a_proc1_increasing_in_rej",
        "FDRCert.Checkers.verifyFD3a_sound",
    ),
    "FD3b": (
        "FDRCert.FD3.fd3b_fallback_mass_conservation",
        "FDRCert.FD3.fd3b_fallback_level_le_alpha",
        "FDRCert.FD3.fd3b_harmonic_shrinkage",
        "FDRCert.Checkers.verifyFD3b_sound",
    ),
    "FD4a": (
        "FDRCert.FD4.fd4a_carving_thresh_bounds",
        "FDRCert.FD4.fd4a_fisher_info_conservation",
        "FDRCert.Checkers.verifyFD4a_sound",
    ),
    "FD4b": (
        "FDRCert.FD4.fd4b_chebyshev_split",
        "FDRCert.FD4.fd4b_conditional_type1_le_alpha",
        "FDRCert.Checkers.verifyFD4b_sound",
    ),
    "FD5a": (
        "FDRCert.FD5.fd5a_ripr_normalization",
        "FDRCert.FD5.fd5a_ripr_tv_distance_eq_eps0",
        "FDRCert.FD5.fd5a_composite_null_e_validity",
        "FDRCert.Checkers.verifyFD5a_sound",
    ),
    "FD5b": (
        "FDRCert.FD5.fd5b_convex_mixture_closure",
        "FDRCert.FD5.fd5b_supermartingale_chain",
        "FDRCert.Checkers.verifyFD5b_sound",
    ),
    "FD6a": (
        "FDRCert.FD6.fd6a_etd_bounds",
        "FDRCert.FD6.fd6a_shortlist_fdr_bounds",
        "FDRCert.FD6.fd6a_etd_fdr_duality",
        "FDRCert.FD6.fd6a_etd_mono_fdr_anti",
        "FDRCert.Checkers.verifyFD6a_sound",
    ),
    "FD6b": (
        "FDRCert.FD6.fd6b_singleton_rescue_sound",
        "FDRCert.FD6.fd6b_diffuse_noise_abstain",
        "FDRCert.Checkers.verifyFD6b_sound",
    ),
    "FD7a": (
        "FDRCert.FD7.fd7a_prior_odds_bounds",
        "FDRCert.FD7.fd7a_prior_odds_strict_mono",
        "FDRCert.FD7.fd7a_prior_odds_identity",
        "FDRCert.FD7.fd7a_binomial_thinning_shrink",
        "FDRCert.Checkers.verifyFD7a_sound",
    ),
    "FD7b": (
        "FDRCert.FD7.fd7b_soft_rerank_bounded_margin",
        "FDRCert.FD7.fd7b_soft_rerank_null_invariance",
        "FDRCert.Checkers.verifyFD7b_sound",
    ),
    "FD8a": (
        "FDRCert.FD8.fd8a_bb_level_bounds",
        "FDRCert.FD8.fd8a_bb_strict_shrinkage",
        "FDRCert.FD8.fd8a_bb_bh_reduction",
        "FDRCert.Checkers.verifyFD8a_sound",
    ),
    "FD8b": (
        "FDRCert.FD8.fd8b_bb_selective_fdr_bound",
        "FDRCert.FD8.fd8b_bb_stepup_threshold_mono",
        "FDRCert.Checkers.verifyFD8b_sound",
    ),
}

ANALYTIC_BRIDGES_BY_PILLAR: dict[str, tuple[str, ...]] = {
    "FD1a": (
        "arXiv:2611.33892 Prop. 2.7 / Cor. 4.15 continuous multivariate Gaussian "
        "PRDS intersection-union correlation certification",
    ),
    "FD1b": (
        "arXiv:2611.33892 Prop. 2.7 / Cor. 4.15 continuous multivariate Gaussian "
        "PRDS intersection-union correlation certification",
    ),
    "FD2a": ("arXiv:2611.24555 Thm. 3.1 / Thm. 3.5 Lebesgue-measure density-compound expectations",),
    "FD2b": ("arXiv:2611.24555 Thm. 3.1 / Thm. 3.5 Lebesgue-measure density-compound expectations",),
    "FD3a": ("arXiv:2611.20490 Thm. 1-4 continuous-measure history-based PRDS/PLTDN induction",),
    "FD3b": ("arXiv:2611.20490 Thm. 1-4 continuous-measure history-based PRDS/PLTDN induction",),
    "FD4a": ("arXiv:2611.07459 Lem. 2 / Thm. 12 asymptotic pointwise-uniform p-thinning convergence",),
    "FD4b": ("arXiv:2611.07459 Lem. 2 / Thm. 12 asymptotic pointwise-uniform p-thinning convergence",),
    "FD5a": ("arXiv:2611.02130 Lem. 2.4 asymptotic KL growth-rate optimality of M_n^CK",),
    "FD5b": ("arXiv:2611.02130 Lem. 2.4 asymptotic KL growth-rate optimality of M_n^CK",),
    "FD6a": (
        "doi:10.64898/2026.12.10.772706 LCB-logistic empirical probability calibration on "
        "held-out experimental benchmarks (finite shortlist expectations exact)",
    ),
    "FD6b": (
        "doi:10.64898/2026.12.10.772706 2D Singleton-Rescue Pareto operating point calibration "
        "on rare narrow-specificity targets",
    ),
    "FD7a": (
        "doi:10.64898/2026.12.10.772706 invariant likelihood-ratio assumption under prior-shift "
        "transport and exchangeable binomial panel thinning",
    ),
    "FD7b": (
        "doi:10.64898/2026.12.10.772706 contextual prior log-odds calibration & mechanistic "
        "null-control validity",
    ),
    "FD8a": (
        "Benjamini-Bogomolov (2014) & doi:10.64898/2026.12.10.772706 Stage-1 family selection "
        "independence/PRDS regularity for selective FDR control",
    ),
    "FD8b": (
        "Benjamini-Bogomolov (2014) & doi:10.64898/2026.12.10.772706 within-family BH PRDS "
        "validity conditional on Stage-1 family selection",
    ),
}


class FDRCertError(RuntimeError):
    """Fail-closed exception raised by FDRCert verifiers, shims, and tamper guards."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


@dataclass(frozen=True)
class FDRCertReceipt:
    """Tamper-evident canonical receipt separating kernel theorems from analytic bridges."""

    schema_version: str
    pillar: str
    verdict: bool
    error_code: str | None
    residual: str
    payload_sha256: str
    kernel_certified_theorems: tuple[str, ...]
    analytic_bridge_assumptions: tuple[str, ...]
    zero_float_tcb: bool
    details: dict[str, Any]
    receipt_sha256: str

    def body_dict(self) -> dict[str, Any]:
        return {
            "analytic_bridge_assumptions": list(self.analytic_bridge_assumptions),
            "details": self.details,
            "error_code": self.error_code,
            "kernel_certified_theorems": list(self.kernel_certified_theorems),
            "payload_sha256": self.payload_sha256,
            "pillar": self.pillar,
            "residual": self.residual,
            "schema_version": self.schema_version,
            "verdict": self.verdict,
            "zero_float_tcb": self.zero_float_tcb,
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.body_dict()
        out["receipt_sha256"] = self.receipt_sha256
        return out


def build_receipt(
    *,
    pillar: str,
    verdict: bool,
    residual: Fraction,
    canonical_payload: dict[str, Any],
    error_code: str | None = None,
    details: dict[str, Any] | None = None,
    extra_analytic_bridges: tuple[str, ...] = (),
    require_bridge_quarantine: bool = True,
) -> FDRCertReceipt:
    """Construct a tamper-evident SHA-256 receipt with explicit analytic-bridge quarantine."""
    if pillar not in KERNEL_THEOREMS_BY_PILLAR:
        raise FDRCertError(CODE_SCHEMA_OR_INTEGRITY_FAIL, f"Unknown pillar {pillar!r}")
    bridges = ANALYTIC_BRIDGES_BY_PILLAR[pillar] + extra_analytic_bridges
    if require_bridge_quarantine and not bridges:
        raise FDRCertError(
            CODE_SOLVER_ZERO_TRUST_VETO,
            "Analytic-bridge quarantine cannot be empty for continuous-to-discrete pillars.",
        )
    if verdict and error_code is not None:
        raise FDRCertError(
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            "Accepted receipt cannot carry a non-null error_code.",
        )
    if not verdict and error_code is None:
        raise FDRCertError(
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            "Rejected receipt must carry an explicit fail-closed error_code.",
        )

    payload_sha = hashlib.sha256(canonical_json(canonical_payload).encode("utf-8")).hexdigest()
    body = {
        "analytic_bridge_assumptions": list(bridges),
        "details": details if details is not None else {},
        "error_code": error_code,
        "kernel_certified_theorems": list(KERNEL_THEOREMS_BY_PILLAR[pillar]),
        "payload_sha256": payload_sha,
        "pillar": pillar,
        "residual": format_rat_q(residual),
        "schema_version": "fdrcert-receipt-v1",
        "verdict": verdict,
        "zero_float_tcb": True,
    }
    receipt_sha = hashlib.sha256(canonical_json(body).encode("utf-8")).hexdigest()
    return FDRCertReceipt(
        schema_version="fdrcert-receipt-v1",
        pillar=pillar,
        verdict=verdict,
        error_code=error_code,
        residual=format_rat_q(residual),
        payload_sha256=payload_sha,
        kernel_certified_theorems=KERNEL_THEOREMS_BY_PILLAR[pillar],
        analytic_bridge_assumptions=bridges,
        zero_float_tcb=True,
        details=details if details is not None else {},
        receipt_sha256=receipt_sha,
    )


def verify_receipt_integrity(receipt: FDRCertReceipt | dict[str, Any]) -> bool:
    """Fail-closed SHA-256 tamper verification on a receipt object or JSON dict."""
    if isinstance(receipt, FDRCertReceipt):
        data = receipt.to_dict()
    elif isinstance(receipt, dict):
        data = dict(receipt)
    else:
        raise FDRCertError(CODE_SCHEMA_OR_INTEGRITY_FAIL, "Receipt must be FDRCertReceipt or dict.")

    expected_keys = {
        "schema_version",
        "pillar",
        "verdict",
        "error_code",
        "residual",
        "payload_sha256",
        "kernel_certified_theorems",
        "analytic_bridge_assumptions",
        "zero_float_tcb",
        "details",
        "receipt_sha256",
    }
    if set(data.keys()) != expected_keys:
        raise FDRCertError(
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            f"Receipt schema mismatch: keys={sorted(data.keys())}",
        )
    if data["zero_float_tcb"] is not True:
        raise FDRCertError(CODE_SOLVER_ZERO_TRUST_VETO, "Receipt zero_float_tcb flag tampered.")
    if not data["analytic_bridge_assumptions"]:
        raise FDRCertError(
            CODE_SOLVER_ZERO_TRUST_VETO,
            "Unmarked analytic-bridge assumptions rejected (zero-trust quarantine).",
        )
    claimed_sha = data["receipt_sha256"]
    body = {k: v for k, v in data.items() if k != "receipt_sha256"}
    actual_sha = hashlib.sha256(canonical_json(body).encode("utf-8")).hexdigest()
    if not isinstance(claimed_sha, str) or claimed_sha != actual_sha:
        raise FDRCertError(
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            f"Receipt SHA-256 tamper detected: claimed={claimed_sha!r} != actual={actual_sha!r}",
        )
    return True
