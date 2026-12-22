"""Phase 0 Pure-Init Lean 4.37.0 gate: lake build, axioms, golden vectors, 16 neg controls."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"

FORBIDDEN_TOKENS = [
    "Classical.choice",
    "sorryAx",
    "native_decide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "bv_decide",
    "grind",
    "Mathlib",
]


def _lean_env() -> dict[str, str]:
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
    return env


def test_toolchain_and_lexical_hygiene() -> None:
    assert not (REPO_ROOT / "lean-toolchain").exists(), "No repo-root lean-toolchain permitted"
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.37.0"
    manifest = json.loads((LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    assert manifest["packages"] == []

    pos_files = [
        LEAN_DIR / "FDRCert.lean",
        LEAN_DIR / "Challenge.lean",
        LEAN_DIR / "VerifyAxioms.lean",
        LEAN_DIR / "EmitGoldenVectors.lean",
        *sorted((LEAN_DIR / "FDRCert").glob("*.lean")),
    ]
    assert len(pos_files) == 14

    total_theorems = 0
    for fpath in pos_files:
        text = fpath.read_text(encoding="utf-8")
        # Strip comments when checking forbidden tactics/axioms in code
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code_only = re.sub(r"--.*", "", code_only)
        for tok in FORBIDDEN_TOKENS:
            assert tok not in code_only, f"Forbidden token {tok!r} in {fpath.name}"
        assert not re.search(r"\bsorry\b", code_only), f"Forbidden sorry in {fpath.name}"
        if fpath.parent.name == "FDRCert":
            total_theorems += len(re.findall(r"(?m)^theorem\s+", code_only))

    assert total_theorems >= 50, f"Expected >= 50 constructive theorems, found {total_theorems}"


def test_sequential_lake_build_axioms_and_golden_vectors() -> None:
    env = _lean_env()

    p_build = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_build.returncode == 0, f"lake build failed:\n{p_build.stdout}\n{p_build.stderr}"

    p_axioms = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_axioms.returncode == 0, f"VerifyAxioms failed:\n{p_axioms.stdout}\n{p_axioms.stderr}"

    p_emit = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            "EmitGoldenVectors.lean",
        ],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_emit.returncode == 0, f"EmitGoldenVectors failed:\n{p_emit.stdout}\n{p_emit.stderr}"

    gv_path = ARTIFACTS_DIR / "golden_vectors.json"
    sha_path = ARTIFACTS_DIR / "golden_vectors.json.sha256"
    assert gv_path.is_file() and sha_path.is_file()
    raw = gv_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    recorded_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    assert actual_sha == recorded_sha
    doc = json.loads(raw.decode("utf-8"))
    assert doc["count"] == len(doc["vectors"]) == 80
    for vec in doc["vectors"]:
        assert vec["expected_verdict"] == vec["lean_verdict"]


def test_all_sixteen_negative_controls_refuted_by_kernel() -> None:
    env = _lean_env()
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 16
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{nf.name} unexpectedly exited {proc.returncode}: {combined}"
        assert "proved that the proposition" in combined and "is false" in combined, (
            f"{nf.name} failed for non-refutation reason: {combined}"
        )
        assert "unknown module" not in combined.lower()
        assert "unexpected token" not in combined.lower()
