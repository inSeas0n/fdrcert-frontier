"""Tests for 4-way bit-exact parity (Lean <-> C11 AVX-512F <-> C11 Scalar <-> Python) and 0.0-ULP SIMD."""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from fdrcert.avx512_bridge import FDRCertNativeBridge, assert_bit_identical_f64
from fdrcert.rat_q import format_rat_q, harmonic_q
from fdrcert.shims import certify_payload

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_four_way_bit_exact_golden_parity() -> None:
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    sha_path = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    raw = gv_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    assert actual_sha == expected_sha

    doc = json.loads(raw.decode("utf-8"))
    vectors = doc["vectors"]
    assert len(vectors) == 80

    bridge = FDRCertNativeBridge()
    assert bridge.abi_version == 10100
    if sys.platform == "win32":
        assert bridge.compiled_with_avx512f is True
        assert bridge.has_avx512f is True

    for vec in vectors:
        pillar = vec["pillar"]
        inputs = vec["inputs"]
        exp_v = bool(vec["expected_verdict"])
        exp_r = str(vec["expected_residual"])

        py_rc = certify_payload(pillar, inputs, fail_closed=False)
        c_avx_v, c_avx_r = bridge.evaluate_golden_vector(pillar, inputs, backend="avx512")
        c_sca_v, c_sca_r = bridge.evaluate_golden_vector(pillar, inputs, backend="scalar")

        assert py_rc.verdict == exp_v, f"Python verdict mismatch on {vec['id']}"
        assert py_rc.residual == exp_r, f"Python residual mismatch on {vec['id']}"
        assert c_avx_v == exp_v, f"C AVX-512 verdict mismatch on {vec['id']}"
        assert format_rat_q(c_avx_r) == exp_r, f"C AVX-512 residual mismatch on {vec['id']}"
        assert c_sca_v == exp_v, f"C scalar verdict mismatch on {vec['id']}"
        assert format_rat_q(c_sca_r) == exp_r, f"C scalar residual mismatch on {vec['id']}"


@pytest.mark.parametrize("batch", [1, 7, 8, 9, 15, 17, 63, 257])
def test_simd_zero_ulp_bit_identity_across_batch_widths(batch: int) -> None:
    bridge = FDRCertNativeBridge()
    rng = np.random.default_rng(1000 + batch)

    # 1. FD1 wBH step-up
    m = 32
    ratios_soa = np.ascontiguousarray(np.sort(rng.uniform(0.0001, 0.25, size=(m, batch)), axis=0))
    k_a, m_a = bridge.wbh_stepup_batch(ratios_soa, 0.1, backend="avx512")
    k_s, m_s = bridge.wbh_stepup_batch(ratios_soa, 0.1, backend="scalar")
    assert np.array_equal(k_a, k_s)
    assert_bit_identical_f64(m_a, m_s, f"wbh_margin_b{batch}")

    # 2. FD2 SL argmin
    p_soa = np.ascontiguousarray(np.sort(rng.uniform(0.0001, 0.99, size=(m, batch)), axis=0))
    r_a, o_a = bridge.sl_argmin_batch(p_soa, 0.1, backend="avx512")
    r_s, o_s = bridge.sl_argmin_batch(p_soa, 0.1, backend="scalar")
    assert np.array_equal(r_a, r_s)
    assert_bit_identical_f64(o_a, o_s, f"sl_obj_b{batch}")

    # 3. FD3 fallback + harmonic
    w_raw = rng.uniform(0.1, 2.0, size=(m, batch))
    w_soa = np.ascontiguousarray(w_raw / np.sum(w_raw, axis=0, keepdims=True))
    d_soa = np.ascontiguousarray((rng.uniform(0.0, 1.0, size=(m, batch)) < 0.4).astype(np.uint8))
    alpha_vec = np.ascontiguousarray(rng.uniform(0.02, 0.1, size=(batch,)))
    c_factors = np.array(
        [float(Fraction(1, 1) + harmonic_q(m) - harmonic_q(m - i + 1)) for i in range(1, m + 1)],
        dtype=np.float64,
    )
    sp_a, mx_a, hm_a = bridge.fallback_harmonic_batch(w_soa, d_soa, alpha_vec, c_factors, backend="avx512")
    sp_s, mx_s, hm_s = bridge.fallback_harmonic_batch(w_soa, d_soa, alpha_vec, c_factors, backend="scalar")
    assert_bit_identical_f64(sp_a, sp_s, f"fb_spent_b{batch}")
    assert_bit_identical_f64(mx_a, mx_s, f"fb_max_b{batch}")
    assert_bit_identical_f64(hm_a, hm_s, f"fb_harm_b{batch}")

    # 4. FD5 TV-ball clipped inner product
    d = 16
    r_raw = rng.uniform(0.1, 1.0, size=(d, batch))
    r_soa = np.ascontiguousarray(r_raw / np.sum(r_raw, axis=0, keepdims=True))
    lr_soa = np.ascontiguousarray(rng.uniform(0.2, 2.5, size=(d, batch)))
    a_vec = np.ascontiguousarray(rng.uniform(0.4, 0.85, size=(batch,)))
    b_vec = np.ascontiguousarray(rng.uniform(1.15, 1.9, size=(batch,)))
    e_a, h_a = bridge.tv_ripr_dot_batch(r_soa, lr_soa, a_vec, b_vec, backend="avx512")
    e_s, h_s = bridge.tv_ripr_dot_batch(r_soa, lr_soa, a_vec, b_vec, backend="scalar")
    assert_bit_identical_f64(e_a, e_s, f"tv_exp_b{batch}")
    assert_bit_identical_f64(h_a, h_s, f"tv_head_b{batch}")

    # 5. Exact int64 dot product parity (including negative numbers & large 32-bit+ terms)
    ai = rng.integers(-10_000_000, 10_000_000, size=batch, dtype=np.int64)
    bi = rng.integers(-10_000_000, 10_000_000, size=batch, dtype=np.int64)
    assert bridge.exact_dot_i64(ai, bi, backend="avx512") == bridge.exact_dot_i64(ai, bi, backend="scalar")

    # 6. FD6 ETD@K & Singleton-Rescue Pareto gate
    k_fd6 = 16
    probs_fd6 = np.ascontiguousarray(rng.uniform(0.001, 0.4, size=(k_fd6, batch)), dtype=np.float64)
    etd_a, fdr_a, pmax_a, gate_a = bridge.fd6_etd_pareto_batch(probs_fd6, 1.25, 0.25, backend="avx512")
    etd_s, fdr_s, pmax_s, gate_s = bridge.fd6_etd_pareto_batch(probs_fd6, 1.25, 0.25, backend="scalar")
    assert_bit_identical_f64(etd_a, etd_s, f"fd6_etd_b{batch}")
    assert_bit_identical_f64(fdr_a, fdr_s, f"fd6_fdr_b{batch}")
    assert_bit_identical_f64(pmax_a, pmax_s, f"fd6_pmax_b{batch}")
    assert np.array_equal(gate_a, gate_s)

    # 7. FD7 Bayes prior-odds shift & bounded soft additive logit reranking
    probs_fd7 = np.ascontiguousarray(rng.uniform(0.01, 0.99, size=(16, batch)), dtype=np.float64)
    logits_fd7 = np.ascontiguousarray(rng.normal(0.0, 2.0, size=(16, batch)), dtype=np.float64)
    delta_fd7 = np.ascontiguousarray(rng.normal(0.0, 3.0, size=(16, batch)), dtype=np.float64)
    odds_r = np.ascontiguousarray(rng.uniform(0.1, 8.0, size=(batch,)), dtype=np.float64)
    sp7_a, rl7_a = bridge.fd7_prior_odds_rerank_batch(
        probs_fd7, logits_fd7, delta_fd7, odds_r, 2.5, backend="avx512"
    )
    sp7_s, rl7_s = bridge.fd7_prior_odds_rerank_batch(
        probs_fd7, logits_fd7, delta_fd7, odds_r, 2.5, backend="scalar"
    )
    assert_bit_identical_f64(sp7_a, sp7_s, f"fd7_probs_b{batch}")
    assert_bit_identical_f64(rl7_a, rl7_s, f"fd7_logits_b{batch}")

    # 8. FD8 2-stage Benjamini-Bogomolov hierarchical Stage-2 BH sweep
    p_fd8 = np.ascontiguousarray(np.sort(rng.uniform(0.0001, 0.5, size=(m, batch)), axis=0), dtype=np.float64)
    m_fam = np.ascontiguousarray(rng.integers(10, 200, size=(batch,), dtype=np.int32))
    r_sel = np.ascontiguousarray(
        np.maximum(1, (m_fam * rng.uniform(0.1, 1.0, size=(batch,))).astype(np.int32)), dtype=np.int32
    )
    qe_a, kr_a, lt_a = bridge.fd8_bb_stage2_batch(p_fd8, r_sel, m_fam, 0.05, backend="avx512")
    qe_s, kr_s, lt_s = bridge.fd8_bb_stage2_batch(p_fd8, r_sel, m_fam, 0.05, backend="scalar")
    assert_bit_identical_f64(qe_a, qe_s, f"fd8_qeff_b{batch}")
    assert np.array_equal(kr_a, kr_s)
    assert_bit_identical_f64(lt_a, lt_s, f"fd8_thresh_b{batch}")
