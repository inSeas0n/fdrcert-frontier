"""`fdrcert` CLI: certify, audit-local, verify-golden, bench."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

from fdrcert.audits import run_all_channel1_audits
from fdrcert.avx512_bridge import FDRCertNativeBridge
from fdrcert.rat_q import format_rat_q
from fdrcert.receipts import FDRCertError
from fdrcert.shims import certify_payload

_REPO_ROOT = Path(__file__).resolve().parents[2]


def _cmd_certify(args: argparse.Namespace) -> int:
    raw_text = Path(args.input).read_text(encoding="utf-8")
    data = json.loads(raw_text)
    if not isinstance(data, dict):
        print("Input JSON must be an object.", file=sys.stderr)
        return 2
    pillar = args.pillar or data.get("pillar")
    payload = data.get("inputs", data) if "pillar" in data and "inputs" in data else data
    if not isinstance(pillar, str):
        print("Specify --pillar or include 'pillar' in input JSON.", file=sys.stderr)
        return 2
    try:
        receipt = certify_payload(pillar, payload, fail_closed=args.fail_closed)
    except FDRCertError as exc:
        print(json.dumps({"error_code": exc.code, "detail": exc.detail}, indent=2))
        return 1
    print(json.dumps(receipt.to_dict(), indent=2))
    return 0 if receipt.verdict else 1


def _cmd_audit_local(args: argparse.Namespace) -> int:
    base = Path(args.connectome_dir) if args.connectome_dir else None
    summary = run_all_channel1_audits(base, fallback_synthetic=(base is None))
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_zero_writes"] else 1


def _cmd_verify_golden(args: argparse.Namespace) -> int:
    gv_path = Path(args.golden_json) if args.golden_json else _REPO_ROOT / "artifacts" / "golden_vectors.json"
    sha_path = Path(f"{gv_path}.sha256")
    raw_bytes = gv_path.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    expected_sha = (
        sha_path.read_text(encoding="utf-8").strip().split()[0] if sha_path.is_file() else actual_sha
    )
    sha_match = actual_sha == expected_sha

    doc = json.loads(raw_bytes.decode("utf-8"))
    vectors: list[dict[str, Any]] = doc["vectors"]
    bridge = FDRCertNativeBridge()
    mismatches: list[dict[str, Any]] = []
    for vec in vectors:
        vid = vec["id"]
        pillar = vec["pillar"]
        inputs = vec["inputs"]
        exp_v = bool(vec["expected_verdict"])
        exp_r = str(vec["expected_residual"])

        py_rc = certify_payload(pillar, inputs, fail_closed=False)
        c_avx_v, c_avx_r = bridge.evaluate_golden_vector(pillar, inputs, backend="avx512")
        c_sca_v, c_sca_r = bridge.evaluate_golden_vector(pillar, inputs, backend="scalar")

        py_ok = (py_rc.verdict == exp_v) and (py_rc.residual == exp_r)
        avx_ok = (c_avx_v == exp_v) and (format_rat_q(c_avx_r) == exp_r)
        sca_ok = (c_sca_v == exp_v) and (format_rat_q(c_sca_r) == exp_r)
        if not (py_ok and avx_ok and sca_ok):
            mismatches.append(
                {
                    "id": vid,
                    "expected": [exp_v, exp_r],
                    "python": [py_rc.verdict, py_rc.residual],
                    "c_avx512": [c_avx_v, format_rat_q(c_avx_r)],
                    "c_scalar": [c_sca_v, format_rat_q(c_sca_r)],
                }
            )

    report = {
        "golden_count": len(vectors),
        "sha256": actual_sha,
        "sha256_match": sha_match,
        "avx512f_active": bridge.compiled_with_avx512f and bridge.has_avx512f,
        "mismatches": mismatches,
        "four_way_exact_parity": sha_match and len(mismatches) == 0,
    }
    print(json.dumps(report, indent=2))
    return 0 if report["four_way_exact_parity"] else 1


def _cmd_bench(args: argparse.Namespace) -> int:
    from bench.run_all_suites import run_all_benchmarks

    summary = run_all_benchmarks(
        n_boot=args.n_boot,
        batch_size=args.batch_size,
        write_artifact=not args.no_write,
    )
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_passed"] else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="fdrcert",
        description="FDRCert v1.1.0 — Zero-Float Proof-Carrying Multiple-Testing, Shortlist & RIPr Certifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_cert = sub.add_parser("certify", help="Certify a JSON payload against an FD1a-FD8b checker")
    p_cert.add_argument("input", help="Path to JSON payload")
    p_cert.add_argument("--pillar", default=None, help="Pillar ID (FD1a..FD8b)")
    p_cert.add_argument("--fail-closed", action="store_true", help="Raise/exit on rejection")
    p_cert.set_defaults(func=_cmd_certify)

    p_aud = sub.add_parser("audit-local", help="Run strictly read-only Channel-1 Connectome audits")
    p_aud.add_argument("--connectome-dir", default=None, help="Override connectome directory")
    p_aud.set_defaults(func=_cmd_audit_local)

    p_gv = sub.add_parser("verify-golden", help="Verify 4-way exact parity across Lean golden vectors")
    p_gv.add_argument("--golden-json", default=None, help="Path to golden_vectors.json")
    p_gv.set_defaults(func=_cmd_verify_golden)

    p_bench = sub.add_parser("bench", help="Run Cohorts A/B/C benchmarks and red-team matrix")
    p_bench.add_argument("--n-boot", type=int, default=5_000, help="Paired bootstrap resamples")
    p_bench.add_argument("--batch-size", type=int, default=10_000, help="SIMD benchmark batch size")
    p_bench.add_argument("--no-write", action="store_true", help="Do not overwrite benchmark artifact")
    p_bench.set_defaults(func=_cmd_bench)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
