"""Tests for Law 5A1 shims, read-only Channel-1 Connectome audits, and 10-class red-team matrix."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from bench.run_all_suites import run_cohort_c_redteam

from fdrcert.audits import (
    create_synthetic_connectome_dir,
    default_connectome_dir,
    run_all_channel1_audits,
)
from fdrcert.receipts import CODE_FD1A_UNCALIBRATED_FALLBACK, FDRCertError, verify_receipt_integrity
from fdrcert.shims import (
    certify_compound_sl,
    certify_ordered_fallback,
    certify_pcarving,
    certify_tv_ripr,
    certify_wbh,
)


def test_law_5a1_decision_shims_pass_and_fail_closed() -> None:
    @certify_wbh("FD1a")
    def ok_wbh() -> dict[str, Any]:
        return {"c": "1/40", "fw": "1/20", "f0": "1/20", "q0": "1/19", "beta": "1/20", "q": "1/10"}

    @certify_compound_sl("FD2a")
    def ok_sl() -> dict[str, Any]:
        return {"m": 4, "t": "1/10", "es": ["1/2", "1/1", "3/2", "1/1"]}

    @certify_ordered_fallback("FD3b")
    def ok_fb() -> dict[str, Any]:
        return {
            "alpha": "1/10",
            "ws": ["1/2", "1/4", "1/4"],
            "ds": [True, False, True],
            "m": 3,
            "i": 2,
            "level": "3/40",
        }

    @certify_pcarving("FD4a")
    def ok_carve() -> dict[str, Any]:
        return {"alpha": "1/10", "b": "1/2", "eps": "1/2", "iTot": "10/1"}

    @certify_tv_ripr("FD5b")
    def ok_ripr() -> dict[str, Any]:
        return {"lam": "1/2", "e1": "4/5", "e2": "9/10", "m0": "1/1", "es": ["9/10", "4/5", "1/1"]}

    for fn in (ok_wbh, ok_sl, ok_fb, ok_carve, ok_ripr):
        out = fn()
        receipt = out["receipt"]
        assert receipt.verdict is True
        assert verify_receipt_integrity(receipt) is True
        assert getattr(fn, "last_receipt", None) == receipt

    @certify_wbh("FD1a")
    def bad_wbh() -> dict[str, Any]:
        return {"c": "1/20", "fw": "1/1", "f0": "1/10", "q0": "1/19", "beta": "1/20", "q": "1/10"}

    with pytest.raises(FDRCertError) as exc:
        bad_wbh()
    assert exc.value.code == CODE_FD1A_UNCALIBRATED_FALLBACK


def _assert_channel1_report_valid(report: dict[str, Any]) -> None:
    assert report["all_zero_writes"] is True

    ev = report["anchors"]["ev_calibration"]
    assert ev["zero_writes"] is True
    assert ev["row_count"] == 65
    assert verify_receipt_integrity(ev["fd1"]["fd1a_receipt"]) is True
    assert verify_receipt_integrity(ev["fd1"]["fd1b_receipt"]) is True
    assert verify_receipt_integrity(ev["fd2"]["fd2a_receipt"]) is True
    assert verify_receipt_integrity(ev["fd2"]["fd2b_receipt"]) is True

    aaeli = report["anchors"]["aaeli_state"]
    assert aaeli["zero_writes"] is True
    assert aaeli["observation_count"] == 60
    assert aaeli["fd3"]["fallback_spent"] == "1/20"
    assert verify_receipt_integrity(aaeli["fd3"]["fd3a_receipt"]) is True
    assert verify_receipt_integrity(aaeli["fd3"]["fd3b_receipt"]) is True
    assert verify_receipt_integrity(aaeli["fd5"]["fd5a_receipt"]) is True
    assert verify_receipt_integrity(aaeli["fd5"]["fd5b_receipt"]) is True

    ledger = report["anchors"]["ledger"]
    assert ledger["zero_writes"] is True
    assert ledger["total_runs"] == 100
    assert ledger["graveyard_count"] == 81
    assert ledger["fd4"]["selection_fraction_b"] == "19/100"
    assert ledger["fd4"]["carving_threshold_xi"] == "19/2000"
    assert verify_receipt_integrity(ledger["fd4"]["fd4a_receipt"]) is True
    assert verify_receipt_integrity(ledger["fd4"]["fd4b_receipt"]) is True


def test_strictly_readonly_channel1_connectome_audits(tmp_path: Path) -> None:
    synth_dir = create_synthetic_connectome_dir(tmp_path / "connectome")
    synth_report = run_all_channel1_audits(synth_dir)
    _assert_channel1_report_valid(synth_report)

    local_dir = default_connectome_dir()
    if all(
        (local_dir / name).is_file()
        for name in ("ev_calibration.sqlite", "aaeli_state.sqlite", "ledger.sqlite")
    ):
        local_report = run_all_channel1_audits(local_dir)
        _assert_channel1_report_valid(local_report)


def test_ten_class_redteam_zero_fn_zero_fp() -> None:
    res = run_cohort_c_redteam()
    assert res["primary_attack_classes"] == 10
    assert res["false_negatives"] == 0
    assert res["false_positives"] == 0
    assert res["passed"] is True
