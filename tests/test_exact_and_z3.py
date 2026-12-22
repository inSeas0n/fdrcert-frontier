"""Tests for 48/48 Z3 verification, exact RatQ engines (FD1-FD8), RIPr solver, and bridge quarantine."""

from __future__ import annotations

from fractions import Fraction

import pytest
import z3
from proofs.symbolic.verify_fdrcert_z3 import run_all_z3_checks

from fdrcert.bb_hierarchical import (
    bb_stage2_level_exact,
    bb_stepup_threshold_exact,
    bb_two_stage_bh_exact,
)
from fdrcert.compound_sl import compute_sl_rejection_exact, peeled_bfdr_exact, prop33_inflation_exact
from fdrcert.ir import FD1aCert
from fdrcert.ordered_fallback import fallback_levels_exact, harmonic_factor_exact, proc1_threshold_exact
from fdrcert.pcarving import carving_threshold_exact
from fdrcert.prior_odds_rerank import (
    prior_odds_ratio_exact,
    prior_odds_shift_exact,
    soft_rerank_exact,
    thinned_rank_exact,
)
from fdrcert.rat_q import MAX_SAFE_JSON_INT, RatQError, lift_float_to_rat_q, parse_rat_q
from fdrcert.receipts import (
    CODE_SCHEMA_OR_INTEGRITY_FAIL,
    CODE_SOLVER_ZERO_TRUST_VETO,
    FDRCertError,
    verify_receipt_integrity,
)
from fdrcert.shims import certify_payload, enforce_z3_zero_trust
from fdrcert.shortlist_etd import (
    etd_at_k_exact,
    shortlist_fdr_exact,
    singleton_rescue_gate_exact,
)
from fdrcert.tv_ripr import certify_fd5a, solve_tv_ripr_exact
from fdrcert.wbh_certified import calibrated_fallback_q0, certify_fd1a, wbh_stepup_exact


def test_z3_48_of_48_symbolic_verification() -> None:
    summary = run_all_z3_checks()
    assert summary["total"] == 48
    assert summary["passed"] == 48
    assert summary["all_passed"] is True
    assert summary["elapsed_ms"] < 15_000.0


def test_exact_rat_q_validators() -> None:
    assert parse_rat_q("3/4") == Fraction(3, 4)
    assert parse_rat_q(5) == Fraction(5, 1)
    assert lift_float_to_rat_q(0.25) == Fraction(1, 4)

    for bad in (float("nan"), float("inf"), 0.5, True, "1/0", "1/-3", "0.25", MAX_SAFE_JSON_INT + 1):
        with pytest.raises(RatQError):
            parse_rat_q(bad)


def test_exact_engines_and_ripr_solver() -> None:
    # FD1
    assert calibrated_fallback_q0(Fraction(1, 10), Fraction(1, 20)) == Fraction(1, 19)
    k, _, ratios = wbh_stepup_exact(
        [Fraction(1, 100), Fraction(1, 20), Fraction(1, 2)],
        [Fraction(3, 2), Fraction(1, 1), Fraction(1, 2)],
        Fraction(1, 10),
    )
    assert k == 2 and len(ratios) == 2

    # FD2
    r_sl, _ = compute_sl_rejection_exact(
        [Fraction(1, 100), Fraction(1, 50), Fraction(1, 2), Fraction(4, 5)],
        Fraction(1, 10),
    )
    assert r_sl == 2
    assert peeled_bfdr_exact(Fraction(1, 10), Fraction(1, 10), 1) < Fraction(1, 10) / Fraction(1, 10)
    assert prop33_inflation_exact(Fraction(1, 10), 3) > Fraction(1, 10)

    # FD3
    t1 = proc1_threshold_exact(Fraction(1, 10), 10, 3, 1)
    t2 = proc1_threshold_exact(Fraction(1, 10), 10, 4, 1)
    t3 = proc1_threshold_exact(Fraction(1, 10), 10, 4, 2)
    assert Fraction(0, 1) < t2 < t1 < Fraction(1, 1)
    assert t2 < t3
    _, spent = fallback_levels_exact(
        Fraction(1, 10),
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)],
        [True, False, True],
    )
    assert spent == Fraction(1, 10)
    assert harmonic_factor_exact(3, 3) == Fraction(11, 6)

    # FD4
    assert carving_threshold_exact(Fraction(1, 10), Fraction(1, 2)) == Fraction(1, 20)
    assert carving_threshold_exact(Fraction(1, 10), Fraction(1, 50)) == Fraction(1, 100)

    # FD5 exact O(d log d) KKT RIPr solver on 5-point simplex
    p = [Fraction(1, 5)] * 5
    u = [Fraction(2, 5), Fraction(3, 10), Fraction(3, 20), Fraction(1, 10), Fraction(1, 20)]
    cert = solve_tv_ripr_exact(p, u, Fraction(1, 10))
    rc = certify_fd5a(cert, fail_closed=True)
    assert rc.verdict is True
    verify_receipt_integrity(rc)

    # FD6 ETD@K, Shortlist-FDR duality & PINK1 singleton rescue
    pink1 = [Fraction(34, 100)] + [Fraction(1, 100)] * 9
    assert etd_at_k_exact(pink1, 10) == Fraction(43, 100)
    assert shortlist_fdr_exact(pink1, 10) == Fraction(957, 1000)
    assert singleton_rescue_gate_exact(pink1, 10, Fraction(5, 4), Fraction(1, 4)) is True
    assert singleton_rescue_gate_exact([Fraction(7, 100)] * 10, 10, Fraction(5, 4), Fraction(1, 4)) is False

    # FD7 Bayes prior-odds transport, binomial thinning & bounded soft reranking
    r_odds = prior_odds_ratio_exact(Fraction(1, 10), Fraction(1, 2))
    assert r_odds == Fraction(9, 1)
    assert prior_odds_shift_exact(Fraction(1, 4), Fraction(1, 1)) == Fraction(1, 4)
    assert prior_odds_shift_exact(Fraction(1, 4), r_odds) < prior_odds_shift_exact(Fraction(3, 5), r_odds)
    assert thinned_rank_exact(10, 100, 25) == Fraction(1 + 24 * 9 / 99).limit_denominator(100) or (
        thinned_rank_exact(10, 100, 25) == Fraction(1, 1) + Fraction(24 * 9, 99)
    )
    assert soft_rerank_exact(Fraction(4, 5), Fraction(0, 1)) == Fraction(4, 5)
    assert soft_rerank_exact(Fraction(4, 5), Fraction(-2, 1), max_abs_delta=Fraction(1, 4)) == Fraction(
        11, 20
    )

    # FD8 2-stage Benjamini-Bogomolov hierarchical FDR
    assert bb_stage2_level_exact(Fraction(1, 20), 2, 10) == Fraction(1, 100)
    assert bb_stage2_level_exact(Fraction(1, 20), 10, 10) == Fraction(1, 20)
    assert bb_stepup_threshold_exact(Fraction(1, 20), 2, 10, 1, 5) < bb_stepup_threshold_exact(
        Fraction(1, 20), 2, 10, 2, 5
    )
    bb_res = bb_two_stage_bh_exact(
        [
            [Fraction(1, 500), Fraction(1, 2)],
            [Fraction(1, 50), Fraction(1, 2)],
            [Fraction(1, 2), Fraction(4, 5)],
        ],
        Fraction(3, 100),
        selected_indices=[0, 1],
    )
    assert bb_res["q_eff"] == "1/50"
    assert bb_res["rejections_by_family"][0] == 1


def test_zero_trust_z3_unknown_and_analytic_bridge_quarantine() -> None:
    with pytest.raises(FDRCertError) as exc_info:
        enforce_z3_zero_trust(z3.unknown, context="test_unknown")
    assert exc_info.value.code == CODE_SOLVER_ZERO_TRUST_VETO

    rc = certify_fd1a(
        FD1aCert(
            c=Fraction(1, 40),
            fw=Fraction(1, 20),
            f0=Fraction(1, 20),
            q0=Fraction(1, 19),
            beta=Fraction(1, 20),
            q=Fraction(1, 10),
        )
    )
    assert rc.zero_float_tcb is True
    assert len(rc.kernel_certified_theorems) >= 2
    assert len(rc.analytic_bridge_assumptions) >= 1
    assert verify_receipt_integrity(rc) is True

    # Tampered SHA-256 must fail closed
    tampered = rc.to_dict()
    tampered["residual"] = "999/1"
    with pytest.raises(FDRCertError) as exc_tamper:
        verify_receipt_integrity(tampered)
    assert exc_tamper.value.code == CODE_SCHEMA_OR_INTEGRITY_FAIL

    # Unknown schema key must fail closed
    with pytest.raises(FDRCertError) as exc_key:
        certify_payload("FD3a", {"m": 10, "i": 3, "r": 1, "alpha": "1/10", "bogus": 1})
    assert exc_key.value.code == CODE_SCHEMA_OR_INTEGRITY_FAIL
