"""Tests for 30/30 Z3 symbolic verification, exact RatQ engines, RIPr solver, and bridge quarantine."""

from __future__ import annotations

from fractions import Fraction

import pytest
import z3
from proofs.symbolic.verify_fdrcert_z3 import run_all_z3_checks

from fdrcert.compound_sl import compute_sl_rejection_exact, peeled_bfdr_exact, prop33_inflation_exact
from fdrcert.ir import FD1aCert
from fdrcert.ordered_fallback import fallback_levels_exact, harmonic_factor_exact, proc1_threshold_exact
from fdrcert.pcarving import carving_threshold_exact
from fdrcert.rat_q import MAX_SAFE_JSON_INT, RatQError, lift_float_to_rat_q, parse_rat_q
from fdrcert.receipts import (
    CODE_SCHEMA_OR_INTEGRITY_FAIL,
    CODE_SOLVER_ZERO_TRUST_VETO,
    FDRCertError,
    verify_receipt_integrity,
)
from fdrcert.shims import certify_payload, enforce_z3_zero_trust
from fdrcert.tv_ripr import certify_fd5a, solve_tv_ripr_exact
from fdrcert.wbh_certified import calibrated_fallback_q0, certify_fd1a, wbh_stepup_exact


def test_z3_30_of_30_symbolic_verification() -> None:
    summary = run_all_z3_checks()
    assert summary["total"] == 30
    assert summary["passed"] == 30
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
