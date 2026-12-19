"""Day-0 Palomar 5-kernel pack validation tests (formalization.yaml, comparator.json, agy-verify)."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
FORMALIZATION_YAML = REPO_ROOT / "formalization.yaml"
COMPARATOR_JSON = REPO_ROOT / "comparator.json"
AGY_VERIFY_EXE = Path.home() / ".gemini" / "antigravity" / "bin" / "agy-verify.exe"


def test_formalization_yaml_and_comparator_digests() -> None:
    assert FORMALIZATION_YAML.is_file()
    assert COMPARATOR_JSON.is_file()

    fdoc = yaml.safe_load(FORMALIZATION_YAML.read_text(encoding="utf-8"))
    assert fdoc["version"] == "v0.4"
    assert "FDRCert" in fdoc["project"]["name"]
    assert fdoc["status"]["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    assert fdoc["status"]["sorry_count"] == 0
    assert set(fdoc["status"]["axioms"]).issubset({"propext", "Quot.sound"})
    assert len(fdoc["status"]["main_results"]) == 31

    cdoc = json.loads(COMPARATOR_JSON.read_text(encoding="utf-8"))
    assert cdoc["schema_version"] == "palomar-comparator-v1"
    assert cdoc["lake_dir"] == "lean"
    assert cdoc["challenge_file"] == "lean/Challenge.lean"
    assert len(cdoc["theorem_names"]) == 31
    assert cdoc["paranoid_kernel_receipt"]["kernels_passed"] == [
        "con-leche",
        "con-ron",
        "lean-kernel-challenge",
        "leanchecker-paranoid",
        "nanoda_bin",
    ]
    assert isinstance(cdoc["comparator_hash"], str) and len(cdoc["comparator_hash"]) == 64

    for rel, expected_hex in cdoc["file_sha256"].items():
        fpath = REPO_ROOT / rel
        assert fpath.is_file(), f"Missing comparator file: {rel}"
        actual_hex = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert actual_hex == expected_hex, f"SHA-256 drift in {rel}: {actual_hex} != {expected_hex}"


def test_palomar_five_kernels_under_90_seconds() -> None:
    assert AGY_VERIFY_EXE.is_file(), f"agy-verify.exe missing at {AGY_VERIFY_EXE}"
    env = os.environ.copy()
    env.update(
        {
            "CUDA_VISIBLE_DEVICES": "-1",
            "HIPPO_TELEMETRY": "0",
            "CONNECTOME_DISABLE_LEDGER": "1",
            "ELAN_NO_UPDATE": "1",
            "PYTHONUTF8": "1",
        }
    )
    proc = subprocess.run(
        [
            str(AGY_VERIFY_EXE),
            "publish-audit",
            "--repos",
            "fdrcert-frontier",
            "--paranoid",
            "--palomar-ready",
            "--pretty",
        ],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    payload = json.loads(proc.stdout)
    repo_entry = next(r for r in payload["repos"] if r["repo"] == "fdrcert-frontier")
    assert payload["lean_check_level"] == "KERNEL_PARANOID"
    assert payload["palomar_ready"] is True
    assert payload["duration_ms"] < 90_000
    assert repo_entry["lean_lexical_clean"] is True
    assert repo_entry["palomar_ready"] is True
    assert repo_entry["lean_pos_files"] == 11
    assert repo_entry["lean_neg_files"] == 10
    assert repo_entry["lean_pos_theorems"] >= 50
    assert repo_entry["kernels_passed"] == [
        "con-leche",
        "con-ron",
        "lean-kernel-challenge",
        "leanchecker-paranoid",
        "nanoda_bin",
    ]
    assert repo_entry["paranoid_theorems_checked"] >= 30
