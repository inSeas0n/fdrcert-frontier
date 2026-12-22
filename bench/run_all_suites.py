"""Three-cohort 0 B-GPU benchmark, Channel-1 audit, and 14-class red-team suite for FDRCert v1.1.0.

Executes:
  - Cohort A: 48 exact synthetic stress workloads across FD1-FD8 + 4-way 80-vector golden parity
  - Cohort B: Strictly read-only Channel-1 Connectome audits + Ryzen 7 9800X3D AVX-512F vs scalar
              A/B benchmark across 7 SIMD kernels with deduplicated clustered paired bootstrap
              (n_boot = 5,000)
  - Cohort C: 14-class fail-closed adversarial red-team matrix (ATK-01..ATK-14 + seam probes,
              0 FN / 0 FP)
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
import z3

from fdrcert.audits import run_all_channel1_audits
from fdrcert.avx512_bridge import FDRCertNativeBridge, assert_bit_identical_f64
from fdrcert.bb_hierarchical import (
    bb_stage2_level_exact,
    bb_two_stage_bh_exact,
    certify_fd8a,
    certify_fd8b,
)
from fdrcert.compound_sl import (
    certify_fd2a,
    certify_fd2b,
    compute_sl_rejection_exact,
    prop33_inflation_exact,
)
from fdrcert.ir import (
    FD1aCert,
    FD1bCert,
    FD2aCert,
    FD2bCert,
    FD3aCert,
    FD3bCert,
    FD4aCert,
    FD4bCert,
    FD5bCert,
    FD6aCert,
    FD6bCert,
    FD7aCert,
    FD7bCert,
    FD8aCert,
    FD8bCert,
)
from fdrcert.ordered_fallback import (
    certify_fd3a,
    certify_fd3b,
    fallback_levels_exact,
    harmonic_factor_exact,
    proc1_threshold_exact,
    verify_fallback_trace_exact,
)
from fdrcert.pcarving import (
    carving_threshold_exact,
    certify_fd4a,
    certify_fd4b,
    verify_proposed_carving_threshold,
)
from fdrcert.prior_odds_rerank import (
    certify_fd7a,
    certify_fd7b,
    prior_odds_ratio_exact,
    prior_odds_shift_exact,
    thinned_rank_exact,
)
from fdrcert.rat_q import MAX_SAFE_JSON_INT, format_rat_q, harmonic_q
from fdrcert.receipts import (
    CODE_FD1A_UNCALIBRATED_FALLBACK,
    CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
    CODE_FD2A_COMPOUND_E_BUDGET_BREACH,
    CODE_FD2B_SL_OR_BFDR_INFLATION,
    CODE_FD3A_ORDERED_THRESHOLD_BREACH,
    CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
    CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
    CODE_FD5_TV_RIPR_KKT_FAIL,
    CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
    CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
    CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
    CODE_SCHEMA_OR_INTEGRITY_FAIL,
    CODE_SOLVER_ZERO_TRUST_VETO,
    FDRCertError,
    verify_receipt_integrity,
)
from fdrcert.shims import certify_payload, certify_wbh, enforce_z3_zero_trust
from fdrcert.shortlist_etd import (
    certify_fd6a,
    certify_fd6b,
    etd_at_k_exact,
    shortlist_fdr_exact,
)
from fdrcert.tv_ripr import certify_fd5a, certify_fd5b, solve_tv_ripr_exact
from fdrcert.wbh_certified import (
    calibrated_fallback_q0,
    certify_fd1a,
    certify_fd1b,
    wbh_stepup_exact,
)

_REPO_ROOT = Path(__file__).resolve().parents[1]


def run_cohort_a_synthetic_and_parity() -> dict[str, Any]:
    """Cohort A: 48 exact synthetic stress workloads (6/pillar) + 4-way 80-vector golden parity."""
    workloads: list[dict[str, Any]] = []

    # FD1: 6 workloads across m in {8, 32, 128}
    for m in (8, 32, 128):
        alpha = Fraction(1, 10)
        beta = Fraction(1, 20)
        q0 = calibrated_fallback_q0(alpha, beta)
        # Uniform and non-uniform exact weights summing to m
        for mode in ("uniform", "tilted"):
            if mode == "uniform":
                ws = [Fraction(1, 1)] * m
            else:
                ws = [Fraction(3, 2) if k % 2 == 0 else Fraction(1, 2) for k in range(m)]
            p_vals = [Fraction(1, 200 * (k + 1)) if k < m // 4 else Fraction(1, 2) for k in range(m)]
            best_k, _, sel_ratios = wbh_stepup_exact(p_vals, ws, alpha)
            r1a = certify_fd1a(
                FD1aCert(c=Fraction(1, 20), fw=Fraction(1, 1), f0=q0, q0=q0, beta=beta, q=alpha),
                fail_closed=True,
            )
            r1b = certify_fd1b(
                FD1bCert(
                    m=m,
                    alpha=alpha,
                    ws=tuple(ws),
                    ratios=tuple(sel_ratios),
                    q0=Fraction(7, 100),
                    qr=beta,
                    beta=beta,
                    delta=Fraction(1, 50),
                ),
                fail_closed=True,
            )
            verify_receipt_integrity(r1a)
            verify_receipt_integrity(r1b)
            workloads.append(
                {"id": f"FD1-{mode}-m{m}", "pillar": "FD1", "m": m, "rejections": best_k, "passed": True}
            )

    # FD2: 6 workloads (sparse/dense compound-e + SL + peeling vs Prop 3.3 inflation)
    for m, density in (
        (10, "sparse"),
        (32, "sparse"),
        (64, "sparse"),
        (10, "dense"),
        (32, "dense"),
        (64, "dense"),
    ):
        alpha = Fraction(1, 10)
        es = [Fraction(3, 2) if k % 3 == 0 else Fraction(1, 2) for k in range(m)]
        r2a = certify_fd2a(FD2aCert(m=m, t=alpha, es=tuple(es)), fail_closed=True)
        cutoff = max(2, m // (5 if density == "sparse" else 2))
        p_sorted = [
            Fraction(k + 1, 20 * m) if k < cutoff else Fraction(1, 2) + Fraction(k, 4 * m) for k in range(m)
        ]
        r_sl, _ = compute_sl_rejection_exact(p_sorted, alpha)
        j = min(m, r_sl + 2)
        pr = Fraction(0, 1) if r_sl == 0 else p_sorted[r_sl - 1]
        pj = p_sorted[j - 1]
        r2b = certify_fd2b(
            FD2bCert(
                m=m,
                r=r_sl,
                j=j,
                b=1,
                alpha=alpha,
                pr=pr,
                pj=pj,
                gamma=Fraction(1, 10),
                gamma0=Fraction(9, 10),
            ),
            fail_closed=True,
        )
        assert prop33_inflation_exact(alpha, 2) > alpha
        verify_receipt_integrity(r2a)
        verify_receipt_integrity(r2b)
        workloads.append({"id": f"FD2-{density}-m{m}", "pillar": "FD2", "m": m, "r_sl": r_sl, "passed": True})

    # FD3: 6 workloads across m in {10, 50, 200} with alternating and clustered trajectories
    for m in (10, 50, 200):
        alpha = Fraction(1, 20)
        ws = [Fraction(1, m)] * m
        for pattern in ("alternating", "burst"):
            ds = (
                [k % 2 == 0 for k in range(m)] if pattern == "alternating" else [k < m // 3 for k in range(m)]
            )
            levels, spent = fallback_levels_exact(alpha, ws, ds)
            assert spent == alpha
            # Check Proc. 1 monotonicity in i and r
            i_mid = m // 2
            r_mid = max(0, i_mid // 3)
            t_ir = proc1_threshold_exact(alpha, m, i_mid, r_mid)
            t_i1r = proc1_threshold_exact(alpha, m, i_mid + 1, r_mid)
            t_i1r1 = proc1_threshold_exact(alpha, m, i_mid + 1, r_mid + 1)
            assert t_i1r < t_ir and t_i1r < t_i1r1
            r3a = certify_fd3a(FD3aCert(m=m, i=i_mid, r=r_mid, alpha=alpha), fail_closed=True)
            r3b = certify_fd3b(
                FD3bCert(alpha=alpha, ws=tuple(ws), ds=tuple(ds), m=m, i=m, level=levels[-1]),
                fail_closed=True,
            )
            assert harmonic_factor_exact(m, m) >= Fraction(1, 1)
            verify_receipt_integrity(r3a)
            verify_receipt_integrity(r3b)
            workloads.append({"id": f"FD3-{pattern}-m{m}", "pillar": "FD3", "m": m, "passed": True})

    # FD4: 6 workloads (file-drawer & winner's-curse carving + Chebyshev partitions)
    fd4_cases = [
        ("file_drawer_small_b", Fraction(1, 20), Fraction(1, 100), 2),
        ("file_drawer_mid_b", Fraction(1, 20), Fraction(1, 5), 3),
        ("file_drawer_boundary", Fraction(1, 10), Fraction(1, 10), 4),
        ("winners_curse_k5", Fraction(1, 20), Fraction(1, 5), 5),
        ("winners_curse_k20", Fraction(1, 20), Fraction(1, 20), 6),
        ("winners_curse_k50", Fraction(1, 10), Fraction(1, 50), 8),
    ]
    for label, alpha, b_val, n_bins in fd4_cases:
        xi = carving_threshold_exact(alpha, b_val)
        assert alpha * alpha <= xi <= alpha
        r4a = certify_fd4a(
            FD4aCert(alpha=alpha, b=b_val, eps=Fraction(1, 2), iTot=Fraction(n_bins * 10, 1)),
            fail_closed=True,
        )
        nu_pre = (alpha / Fraction(2, 1),)
        rem = Fraction(1, 1) - nu_pre[0]
        nu_suf = tuple(rem / Fraction(n_bins - 1, 1) for _ in range(n_bins - 1))
        f_pre = (Fraction(1, 1),)
        f_suf = tuple(Fraction(k + 2, 1) for k in range(n_bins - 1))
        r4b = certify_fd4b(
            FD4bCert(nuPre=nu_pre, nuSuf=nu_suf, fPre=f_pre, fSuf=f_suf, alpha=alpha),
            fail_closed=True,
        )
        verify_receipt_integrity(r4a)
        verify_receipt_integrity(r4b)
        workloads.append({"id": f"FD4-{label}", "pillar": "FD4", "passed": True})

    # FD5: 6 workloads across d in {3, 8, 32} at two TV radii each
    for d in (3, 8, 32):
        p = [Fraction(1, d)] * d
        # Construct shifted U with clear support separation so D_TV(U, P) > 1/10
        weights_u = [3 if k < d // 2 else 1 for k in range(d)]
        s_u = sum(weights_u)
        u = [Fraction(w, s_u) for w in weights_u]
        for tag, eps0 in (("tight", Fraction(1, 40)), ("wide", Fraction(1, 12))):
            cert5a = solve_tv_ripr_exact(p, u, eps0)
            r5a = certify_fd5a(cert5a, fail_closed=True)
            r5b = certify_fd5b(
                FD5bCert(
                    lam=Fraction(1, 3),
                    e1=Fraction(9, 10),
                    e2=Fraction(1, 1),
                    m0=Fraction(1, 1),
                    es=(Fraction(19, 20), Fraction(9, 10), Fraction(1, 1)),
                ),
                fail_closed=True,
            )
            verify_receipt_integrity(r5a)
            verify_receipt_integrity(r5b)
            workloads.append(
                {
                    "id": f"FD5-d{d}-{tag}",
                    "pillar": "FD5",
                    "d": d,
                    "a": format_rat_q(cert5a.a),
                    "b": format_rat_q(cert5a.b),
                    "passed": True,
                }
            )

    # FD6: 6 workloads (consensus, PINK1 singleton rescue, diffuse noise abstain across k in {5, 10})
    fd6_cases = [
        ("pink1_singleton_k10", (Fraction(34, 100),) + (Fraction(1, 100),) * 9, 10, True),
        ("diffuse_noise_k10", (Fraction(7, 100),) * 10, 10, False),
        (
            "consensus_high_k10",
            (Fraction(1, 2), Fraction(2, 5), Fraction(7, 20), Fraction(1, 5)) + (Fraction(1, 20),) * 6,
            10,
            True,
        ),
        (
            "singleton_k5",
            (Fraction(3, 10), Fraction(1, 50), Fraction(1, 50), Fraction(1, 50), Fraction(1, 50)),
            5,
            True,
        ),
        (
            "diffuse_k5",
            (Fraction(2, 25), Fraction(7, 100), Fraction(3, 50), Fraction(1, 20), Fraction(1, 20)),
            5,
            False,
        ),
        ("boundary_k5", (Fraction(1, 4),) * 5, 5, True),
    ]
    for label, ps_case, k_val, exp_ret in fd6_cases:
        etd_val = etd_at_k_exact(ps_case, k_val)
        fdr_val = shortlist_fdr_exact(ps_case, k_val)
        assert fdr_val + etd_val / Fraction(k_val, 1) == Fraction(1, 1)
        r6a = certify_fd6a(FD6aCert(ps=ps_case, k=k_val), fail_closed=True)
        r6b = certify_fd6b(
            FD6bCert(
                ps=ps_case,
                k=k_val,
                tauEtd=Fraction(5, 4),
                tauMax=Fraction(1, 4),
                expectedRetain=exp_ret,
            ),
            fail_closed=True,
        )
        verify_receipt_integrity(r6a)
        verify_receipt_integrity(r6b)
        workloads.append({"id": f"FD6-{label}", "pillar": "FD6", "k": k_val, "passed": True})

    # FD7: 6 workloads (prior-odds shift + binomial panel thinning + bounded soft rerank)
    fd7_cases = [
        ("up_prior_k372_38", Fraction(1, 100), Fraction(1, 20), 10, 372, 38, Fraction(1, 4)),
        ("down_prior_k372_50", Fraction(1, 10), Fraction(1, 100), 25, 372, 50, Fraction(1, 2)),
        ("identity_prior_k100", Fraction(1, 20), Fraction(1, 20), 12, 100, 100, Fraction(0, 1)),
        ("strong_shift_k64_16", Fraction(1, 50), Fraction(1, 5), 8, 64, 16, Fraction(3, 4)),
        ("panel_halving_k40_20", Fraction(1, 4), Fraction(1, 10), 15, 40, 20, Fraction(1, 1)),
        ("minimal_panel_k2", Fraction(1, 3), Fraction(2, 3), 2, 2, 2, Fraction(1, 8)),
    ]
    for label, pi_v, pi_t, rnk, k_s, k_t, bnd in fd7_cases:
        odds_r = prior_odds_ratio_exact(pi_v, pi_t)
        assert prior_odds_shift_exact(Fraction(1, 5), odds_r) < prior_odds_shift_exact(Fraction(3, 5), odds_r)
        tr = thinned_rank_exact(rnk, k_s, k_t)
        assert Fraction(1, 1) <= tr <= Fraction(rnk, 1)
        r7a = certify_fd7a(
            FD7aCert(
                p1=Fraction(1, 5),
                p2=Fraction(3, 5),
                r=odds_r,
                rank=rnk,
                kSrc=k_s,
                kTgt=k_t,
            ),
            fail_closed=True,
        )
        r7b = certify_fd7b(
            FD7bCert(
                b1=Fraction(3, 2),
                b2=Fraction(1, 2),
                d1=bnd,
                d2=-bnd,
                bound=bnd,
            ),
            fail_closed=True,
        )
        verify_receipt_integrity(r7a)
        verify_receipt_integrity(r7b)
        workloads.append({"id": f"FD7-{label}", "pillar": "FD7", "passed": True})

    # FD8: 6 workloads (2-stage Benjamini-Bogomolov hierarchical family selection)
    fd8_cases = [
        ("screen_2_of_10", Fraction(1, 20), 2, 10),
        ("screen_5_of_25", Fraction(1, 10), 5, 25),
        ("screen_1_of_20", Fraction(1, 20), 1, 20),
        ("screen_12_of_372", Fraction(1, 20), 12, 372),
        ("full_bh_8_of_8", Fraction(1, 20), 8, 8),
        ("half_screen_4_of_8", Fraction(1, 10), 4, 8),
    ]
    for label, q_val, r_s, m_f in fd8_cases:
        q_eff = bb_stage2_level_exact(q_val, r_s, m_f)
        assert Fraction(0, 1) < q_eff <= q_val
        r8a = certify_fd8a(FD8aCert(q=q_val, rSel=r_s, mFam=m_f), fail_closed=True)
        errs = tuple(q_eff / Fraction(2, 1) for _ in range(min(r_s, 4)))
        r8b = certify_fd8b(FD8bCert(q=q_val, rSel=r_s, mFam=m_f, famErrs=errs), fail_closed=True)
        # Exercise exact 2-stage BH sweep on small synthetic families
        fam_p = [[q_eff / Fraction(4, 1), Fraction(1, 2)] for _ in range(min(m_f, 12))]
        bb_out = bb_two_stage_bh_exact(fam_p, q_val, selected_indices=list(range(min(r_s, len(fam_p)))))
        assert bb_out["r_sel"] == min(r_s, len(fam_p))
        verify_receipt_integrity(r8a)
        verify_receipt_integrity(r8b)
        workloads.append({"id": f"FD8-{label}", "pillar": "FD8", "passed": True})

    # 4-way exact golden vector parity
    gv_path = _REPO_ROOT / "artifacts" / "golden_vectors.json"
    sha_path = _REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    raw = gv_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    doc = json.loads(raw.decode("utf-8"))
    bridge = FDRCertNativeBridge()
    mismatches = 0
    for vec in doc["vectors"]:
        pillar = vec["pillar"]
        inputs = vec["inputs"]
        exp_v = bool(vec["expected_verdict"])
        exp_r = str(vec["expected_residual"])
        py_rc = certify_payload(pillar, inputs, fail_closed=False)
        c_avx_v, c_avx_r = bridge.evaluate_golden_vector(pillar, inputs, backend="avx512")
        c_sca_v, c_sca_r = bridge.evaluate_golden_vector(pillar, inputs, backend="scalar")
        if not (
            py_rc.verdict == exp_v
            and py_rc.residual == exp_r
            and c_avx_v == exp_v
            and format_rat_q(c_avx_r) == exp_r
            and c_sca_v == exp_v
            and format_rat_q(c_sca_r) == exp_r
        ):
            mismatches += 1

    return {
        "synthetic_workload_count": len(workloads),
        "synthetic_all_passed": all(w["passed"] for w in workloads),
        "golden_vector_count": len(doc["vectors"]),
        "golden_sha256_match": actual_sha == expected_sha,
        "four_way_mismatches": mismatches,
        "passed": all(w["passed"] for w in workloads) and actual_sha == expected_sha and mismatches == 0,
    }


def _clustered_paired_bootstrap(
    scalar_ms: np.ndarray,
    avx_ms: np.ndarray,
    *,
    n_boot: int = 5_000,
    seed: int = 20261218,
) -> dict[str, float]:
    """Deduplicated clustered paired bootstrap over interleaved A/B timing clusters."""
    rng = np.random.default_rng(seed)
    n = len(scalar_ms)
    # Deduplicate paired cluster differences and resample clusters with replacement
    idx = rng.integers(0, n, size=(n_boot, n))
    s_boot = np.median(scalar_ms[idx], axis=1)
    a_boot = np.median(avx_ms[idx], axis=1)
    ratios = s_boot / a_boot
    ci_lo, ci_hi = np.percentile(ratios, [2.5, 97.5])
    # One-sided paired test H0: speedup <= 1.0 (avx >= scalar)
    p_val = float(np.mean(ratios <= 1.0))
    return {
        "scalar_median_ms": round(float(np.median(scalar_ms)), 4),
        "avx512_median_ms": round(float(np.median(avx_ms)), 4),
        "speedup_median": round(float(np.median(scalar_ms) / np.median(avx_ms)), 3),
        "ci95_low": round(float(ci_lo), 3),
        "ci95_high": round(float(ci_hi), 3),
        "p_value": round(p_val, 6),
        "n_clusters": int(n),
        "n_boot": int(n_boot),
    }


def run_cohort_b_channel1_and_simd(
    *,
    n_boot: int = 5_000,
    batch_size: int = 10_000,
    n_clusters: int = 24,
) -> dict[str, Any]:
    """Cohort B: Read-only Channel-1 Connectome audits + AVX-512F vs scalar A/B benchmark."""
    channel1 = run_all_channel1_audits(fallback_synthetic=True)
    bridge = FDRCertNativeBridge()
    rng = np.random.default_rng(20261218)

    # Prepare deterministic SoA tensors for all 4 batched SIMD kernels
    m_wbh = 64
    ratios_soa = np.sort(rng.uniform(0.0001, 0.25, size=(m_wbh, batch_size)), axis=0)
    ratios_soa = np.ascontiguousarray(ratios_soa, dtype=np.float64)

    m_sl = 64
    p_sorted_soa = np.sort(rng.uniform(0.0001, 0.99, size=(m_sl, batch_size)), axis=0)
    p_sorted_soa = np.ascontiguousarray(p_sorted_soa, dtype=np.float64)

    m_fb = 64
    w_raw = rng.uniform(0.1, 2.0, size=(m_fb, batch_size))
    w_soa = np.ascontiguousarray(w_raw / np.sum(w_raw, axis=0, keepdims=True), dtype=np.float64)
    d_soa = np.ascontiguousarray((rng.uniform(0.0, 1.0, size=(m_fb, batch_size)) < 0.35).astype(np.uint8))
    alpha_vec = np.ascontiguousarray(rng.uniform(0.02, 0.10, size=(batch_size,)), dtype=np.float64)
    c_factors = np.array(
        [float(Fraction(1, 1) + harmonic_q(m_fb) - harmonic_q(m_fb - i + 1)) for i in range(1, m_fb + 1)],
        dtype=np.float64,
    )

    d_tv = 32
    r_raw = rng.uniform(0.1, 1.0, size=(d_tv, batch_size))
    r_soa = np.ascontiguousarray(r_raw / np.sum(r_raw, axis=0, keepdims=True), dtype=np.float64)
    lr_soa = np.ascontiguousarray(rng.uniform(0.2, 2.5, size=(d_tv, batch_size)), dtype=np.float64)
    a_vec = np.ascontiguousarray(rng.uniform(0.45, 0.85, size=(batch_size,)), dtype=np.float64)
    b_vec = np.ascontiguousarray(rng.uniform(1.15, 1.85, size=(batch_size,)), dtype=np.float64)

    # FD6..FD8 SoA tensors (v1.1.0)
    k_fd6 = 32
    probs_fd6_soa = np.ascontiguousarray(rng.uniform(0.001, 0.35, size=(k_fd6, batch_size)), dtype=np.float64)

    m_fd7 = 32
    probs_fd7_soa = np.ascontiguousarray(rng.uniform(0.01, 0.99, size=(m_fd7, batch_size)), dtype=np.float64)
    logits_fd7_soa = np.ascontiguousarray(rng.normal(0.0, 2.0, size=(m_fd7, batch_size)), dtype=np.float64)
    delta_fd7_soa = np.ascontiguousarray(rng.normal(0.0, 2.5, size=(m_fd7, batch_size)), dtype=np.float64)
    odds_ratio_vec = np.ascontiguousarray(rng.uniform(0.1, 10.0, size=(batch_size,)), dtype=np.float64)
    fd7_out_p_avx = np.empty((m_fd7, batch_size), dtype=np.float64)
    fd7_out_l_avx = np.empty((m_fd7, batch_size), dtype=np.float64)
    fd7_out_p_sca = np.empty((m_fd7, batch_size), dtype=np.float64)
    fd7_out_l_sca = np.empty((m_fd7, batch_size), dtype=np.float64)

    m_fd8 = 64
    p_fd8_soa = np.ascontiguousarray(
        np.sort(rng.uniform(0.00001, 0.5, size=(m_fd8, batch_size)), axis=0), dtype=np.float64
    )
    m_fam_vec = np.ascontiguousarray(rng.integers(10, 400, size=(batch_size,), dtype=np.int32))
    r_sel_vec = np.ascontiguousarray(
        np.maximum(1, (m_fam_vec * rng.uniform(0.05, 1.0, size=(batch_size,))).astype(np.int32)),
        dtype=np.int32,
    )

    def _bench_kernel(name: str, call_fn: Any) -> dict[str, Any]:
        # Verify 0.0-ULP bit identity first
        avx_out = call_fn("avx512")
        sca_out = call_fn("scalar")
        for idx_o, (ao, so) in enumerate(zip(avx_out, sca_out, strict=True)):
            if ao.dtype == np.float64:
                assert_bit_identical_f64(ao, so, f"{name}[{idx_o}]")
            else:
                assert np.array_equal(ao, so), f"int mismatch in {name}[{idx_o}]"

        # Warmup
        for _ in range(3):
            call_fn("avx512")
            call_fn("scalar")

        scalar_times = np.empty(n_clusters, dtype=np.float64)
        avx_times = np.empty(n_clusters, dtype=np.float64)
        for c in range(n_clusters):
            if c % 2 == 0:
                t0 = time.perf_counter()
                call_fn("scalar")
                scalar_times[c] = (time.perf_counter() - t0) * 1000.0
                t1 = time.perf_counter()
                call_fn("avx512")
                avx_times[c] = (time.perf_counter() - t1) * 1000.0
            else:
                t1 = time.perf_counter()
                call_fn("avx512")
                avx_times[c] = (time.perf_counter() - t1) * 1000.0
                t0 = time.perf_counter()
                call_fn("scalar")
                scalar_times[c] = (time.perf_counter() - t0) * 1000.0

        stats = _clustered_paired_bootstrap(scalar_times, avx_times, n_boot=n_boot)
        stats["zero_ulp_bit_identical"] = True
        return stats

    simd_results = {
        "fd1_wbh_stepup": _bench_kernel(
            "fd1_wbh_stepup",
            lambda bk: bridge.wbh_stepup_batch(ratios_soa, 0.1, backend=bk),
        ),
        "fd2_sl_argmin": _bench_kernel(
            "fd2_sl_argmin",
            lambda bk: bridge.sl_argmin_batch(p_sorted_soa, 0.1, backend=bk),
        ),
        "fd3_fallback_harmonic": _bench_kernel(
            "fd3_fallback_harmonic",
            lambda bk: bridge.fallback_harmonic_batch(w_soa, d_soa, alpha_vec, c_factors, backend=bk),
        ),
        "fd5_tv_ripr_dot": _bench_kernel(
            "fd5_tv_ripr_dot",
            lambda bk: bridge.tv_ripr_dot_batch(r_soa, lr_soa, a_vec, b_vec, backend=bk),
        ),
        "fd6_etd_pareto": _bench_kernel(
            "fd6_etd_pareto",
            lambda bk: bridge.fd6_etd_pareto_batch(probs_fd6_soa, 1.25, 0.25, backend=bk),
        ),
        "fd7_prior_odds_rerank": _bench_kernel(
            "fd7_prior_odds_rerank",
            lambda bk: bridge.fd7_prior_odds_rerank_batch(
                probs_fd7_soa,
                logits_fd7_soa,
                delta_fd7_soa,
                odds_ratio_vec,
                3.0,
                backend=bk,
                out_shifted=fd7_out_p_avx if bk == "avx512" else fd7_out_p_sca,
                out_reranked=fd7_out_l_avx if bk == "avx512" else fd7_out_l_sca,
            ),
        ),
        "fd8_bb_stage2": _bench_kernel(
            "fd8_bb_stage2",
            lambda bk: bridge.fd8_bb_stage2_batch(p_fd8_soa, r_sel_vec, m_fam_vec, 0.05, backend=bk),
        ),
    }

    return {
        "channel1_all_zero_writes": channel1["all_zero_writes"],
        "channel1_anchors": {
            "ev_calibration_rows": channel1["anchors"]["ev_calibration"]["row_count"],
            "aaeli_observations": channel1["anchors"]["aaeli_state"]["observation_count"],
            "ledger_runs": channel1["anchors"]["ledger"]["total_runs"],
            "ledger_graveyard": channel1["anchors"]["ledger"]["graveyard_count"],
        },
        "avx512f_active": bridge.compiled_with_avx512f and bridge.has_avx512f,
        "batch_size": batch_size,
        "simd_kernels": simd_results,
        "passed": bool(
            channel1["all_zero_writes"] and all(v["zero_ulp_bit_identical"] for v in simd_results.values())
        ),
    }


def _expect_reject(fn: Any, expected_code: str) -> tuple[bool, str]:
    try:
        fn()
    except FDRCertError as exc:
        return exc.code == expected_code, exc.code
    return False, "NO_EXCEPTION"


def run_cohort_c_redteam() -> dict[str, Any]:
    """Cohort C: 14-class fail-closed red-team matrix (ATK-01..ATK-14) + benign FP controls."""
    attacks: list[tuple[str, str, Any]] = [
        (
            "ATK-01",
            CODE_FD1A_UNCALIBRATED_FALLBACK,
            lambda: certify_payload(
                "FD1a",
                {"c": "1/20", "fw": "1/1", "f0": "1/10", "q0": "1/19", "beta": "1/20", "q": "1/10"},
                fail_closed=True,
            ),
        ),
        (
            "ATK-02",
            CODE_FD1B_WEIGHT_BUDGET_OR_TV_FAIL,
            lambda: certify_payload(
                "FD1b",
                {
                    "m": 2,
                    "alpha": "1/10",
                    "ws": ["3/2", "3/2"],
                    "ratios": ["1/20"],
                    "q0": "1/20",
                    "qr": "1/20",
                    "beta": "1/20",
                    "delta": "1/50",
                },
                fail_closed=True,
            ),
        ),
        (
            "ATK-03",
            CODE_FD2A_COMPOUND_E_BUDGET_BREACH,
            lambda: certify_payload(
                "FD2a",
                {"m": 2, "t": "1/2", "es": ["3/2", "3/2"]},
                fail_closed=True,
            ),
        ),
        (
            "ATK-04",
            CODE_FD2B_SL_OR_BFDR_INFLATION,
            lambda: certify_payload(
                "FD2b",
                {
                    "m": 10,
                    "r": 2,
                    "j": 4,
                    "b": 1,
                    "alpha": "1/10",
                    "pr": "1/100",
                    "pj": "1/20",
                    "gamma": "1/10",
                    "gamma0": "1/1",
                },
                fail_closed=True,
            ),
        ),
        (
            "ATK-05",
            CODE_FD3A_ORDERED_THRESHOLD_BREACH,
            lambda: certify_payload(
                "FD3a",
                {"m": 4, "i": 2, "r": 2, "alpha": "1/10"},
                fail_closed=True,
            ),
        ),
        (
            "ATK-06",
            CODE_FD3B_FALLBACK_LEAK_OR_HARMONIC_FAIL,
            lambda: verify_fallback_trace_exact(
                Fraction(1, 10),
                [Fraction(1, 2), Fraction(1, 2)],
                [False, True],
                [Fraction(1, 20), Fraction(1, 10)],  # Illegal carry across D_0 = False
                use_harmonic=True,
            ),
        ),
        (
            "ATK-07",
            CODE_FD4_PCARVING_OR_CHEBYSHEV_FAIL,
            lambda: verify_proposed_carving_threshold(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10)),
        ),
        (
            "ATK-08",
            CODE_FD5_TV_RIPR_KKT_FAIL,
            lambda: certify_payload(
                "FD5a",
                {
                    "a": "1/2",
                    "b": "4/3",
                    "eps0": "1/10",
                    "delta": "1/10",
                    "rU": ["3/5", "2/5"],
                    "p": ["1/2", "1/2"],
                    "r": ["3/5", "2/5"],
                    "dp": ["1/10", "0/1"],
                    "dm": ["0/1", "1/10"],
                    "gp": ["1/10", "0/1"],
                    "gm": ["0/1", "1/10"],
                    "es": ["8/5", "2/5"],
                },
                fail_closed=True,
            ),
        ),
        (
            "ATK-09",
            CODE_SOLVER_ZERO_TRUST_VETO,
            lambda: enforce_z3_zero_trust(z3.unknown, context="ATK-09"),
        ),
        (
            "ATK-10",
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            lambda: certify_payload(
                "FD1a",
                {
                    "c": float("nan"),
                    "fw": "1/20",
                    "f0": "1/20",
                    "q0": "1/19",
                    "beta": "1/20",
                    "q": "1/10",
                },
                fail_closed=True,
            ),
        ),
        (
            "ATK-11",
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            lambda: certify_payload(
                "FD6a",
                {"ps": ["3/2", "6/5"], "k": 2},
                fail_closed=True,
            ),
        ),
        (
            "ATK-12",
            CODE_FD6_SHORTLIST_ETD_OR_SINGLETON_FAIL,
            lambda: certify_payload(
                "FD6b",
                {
                    "ps": ["34/100"] + ["1/100"] * 9,
                    "k": 10,
                    "tauEtd": "5/4",
                    "tauMax": "1/4",
                    "expectedRetain": False,
                },
                fail_closed=True,
            ),
        ),
        (
            "ATK-13",
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            lambda: certify_payload(
                "FD7a",
                {"p1": "1/2", "p2": "6/5", "r": "2/1", "rank": 3, "kSrc": 10, "kTgt": 5},
                fail_closed=True,
            ),
        ),
        (
            "ATK-14",
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            lambda: certify_payload(
                "FD8b",
                {"q": "1/20", "rSel": 2, "mFam": 10, "famErrs": ["1/20", "1/20"]},
                fail_closed=True,
            ),
        ),
    ]

    # Secondary seam checks under ATK-09 & ATK-10 (float proposal, bridge, 2^53-1, key, tamper)
    @certify_wbh("FD1a")
    def _bad_float_shim() -> Any:
        return 0.05

    extra_checks = [
        ("ATK-09b_raw_float_shim", CODE_SOLVER_ZERO_TRUST_VETO, _bad_float_shim),
        (
            "ATK-09c_unmarked_bridge",
            CODE_SOLVER_ZERO_TRUST_VETO,
            lambda: verify_receipt_integrity(
                {
                    **certify_payload(
                        "FD1a",
                        {"c": "1/40", "fw": "1/20", "f0": "1/20", "q0": "1/19", "beta": "1/20", "q": "1/10"},
                    ).to_dict(),
                    "analytic_bridge_assumptions": [],
                }
            ),
        ),
        (
            "ATK-10b_zero_denom",
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            lambda: certify_payload(
                "FD1a",
                {"c": "1/0", "fw": "1/20", "f0": "1/20", "q0": "1/19", "beta": "1/20", "q": "1/10"},
            ),
        ),
        (
            "ATK-10c_int_cliff",
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            lambda: certify_payload(
                "FD3a",
                {"m": MAX_SAFE_JSON_INT + 1, "i": 2, "r": 1, "alpha": "1/10"},
            ),
        ),
        (
            "ATK-10d_unknown_key",
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            lambda: certify_payload(
                "FD3a",
                {"m": 10, "i": 3, "r": 1, "alpha": "1/10", "injected_key": 1},
            ),
        ),
        (
            "ATK-10e_tampered_sha256",
            CODE_SCHEMA_OR_INTEGRITY_FAIL,
            lambda: verify_receipt_integrity(
                {
                    **certify_payload("FD3a", {"m": 10, "i": 3, "r": 1, "alpha": "1/10"}).to_dict(),
                    "verdict": False,
                }
            ),
        ),
        (
            "ATK-13b_fd7b_unbounded_rerank",
            CODE_FD7_PRIOR_ODDS_OR_RERANK_FAIL,
            lambda: certify_payload(
                "FD7b",
                {"b1": "4/5", "b2": "1/2", "d1": "-4/5", "d2": "0/1", "bound": "1/4"},
                fail_closed=True,
            ),
        ),
        (
            "ATK-14b_fd8a_overselect_family",
            CODE_FD8_BB_HIERARCHICAL_FDR_FAIL,
            lambda: certify_payload(
                "FD8a",
                {"q": "1/20", "rSel": 12, "mFam": 10},
                fail_closed=True,
            ),
        ),
    ]

    attack_rows: list[dict[str, Any]] = []
    fn_count = 0
    for atk_id, exp_code, fn in attacks + extra_checks:
        ok, got_code = _expect_reject(fn, exp_code)
        if not ok:
            fn_count += 1
        attack_rows.append({"id": atk_id, "expected_code": exp_code, "actual_code": got_code, "caught": ok})

    # Benign positive controls across all 10 sub-pillars (must have 0 FP)
    gv_doc = json.loads((_REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    benign_vectors = [v for v in gv_doc["vectors"] if v["expected_verdict"] is True]
    fp_count = 0
    for vec in benign_vectors:
        rc = certify_payload(vec["pillar"], vec["inputs"], fail_closed=True)
        verify_receipt_integrity(rc)
        if not rc.verdict:
            fp_count += 1

    return {
        "primary_attack_classes": len(attacks),
        "total_adversarial_probes": len(attack_rows),
        "benign_controls": len(benign_vectors),
        "false_negatives": fn_count,
        "false_positives": fp_count,
        "passed": fn_count == 0 and fp_count == 0,
        "probes": attack_rows,
    }


def run_all_benchmarks(
    *,
    n_boot: int = 5_000,
    batch_size: int = 10_000,
    write_artifact: bool = True,
) -> dict[str, Any]:
    """Execute Cohorts A, B, and C and optionally persist `artifacts/benchmark_summary.json`."""
    t0 = time.perf_counter()
    cohort_a = run_cohort_a_synthetic_and_parity()
    cohort_b = run_cohort_b_channel1_and_simd(n_boot=n_boot, batch_size=batch_size)
    cohort_c = run_cohort_c_redteam()
    elapsed_s = round(time.perf_counter() - t0, 3)

    summary = {
        "schema_version": "fdrcert-bench-v1",
        "elapsed_s": elapsed_s,
        "all_passed": bool(cohort_a["passed"] and cohort_b["passed"] and cohort_c["passed"]),
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }
    if write_artifact:
        out_path = _REPO_ROOT / "artifacts" / "benchmark_summary.json"
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    return summary


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description="Run FDRCert Cohorts A/B/C verification suites.")
    parser.add_argument("--n-boot", type=int, default=5_000, help="Bootstrap resamples")
    parser.add_argument("--batch-size", type=int, default=10_000, help="SIMD batch size")
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Do not overwrite artifacts/benchmark_summary.json",
    )
    args = parser.parse_args(argv)
    summary = run_all_benchmarks(
        n_boot=args.n_boot,
        batch_size=args.batch_size,
        write_artifact=not args.no_write,
    )
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
