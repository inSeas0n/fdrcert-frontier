/*
 * FDRCert v1.1.0 — Zero-Dependency C11 / AVX-512F Native Screening & Exact Parity DLL
 *
 * Implements:
 *   1. Batched FD1 weighted-BH step-up threshold scan (AVX-512F + bit-identical scalar #else)
 *   2. Batched FD2 Support-Line (SL) argmin sweep (AVX-512F + bit-identical scalar #else)
 *   3. Batched FD3 ordered fallback & harmonic pass (AVX-512F + bit-identical scalar #else)
 *   4. Batched FD5 TV-ball clipped likelihood inner product (AVX-512F + bit-identical scalar #else)
 *   5. Exact cleared-denominator int64_t rational evaluators (AVX-512F epi64 + scalar #else)
 *   6. Batched FD6 top-K ETD@K, Shortlist-FDR & Singleton-Rescue Pareto gate (AVX-512F + scalar)
 *   7. Batched FD7 Bayes prior-odds transport & bounded soft additive reranking (AVX-512F + scalar)
 *   8. Batched FD8 2-stage Benjamini-Bogomolov hierarchical Stage-2 BH sweep (AVX-512F + scalar)
 *
 * Floating-point contraction (FMA) is strictly disabled (/fp:precise + #pragma fp_contract(off))
 * so AVX-512F and portable scalar paths achieve 0.0-ULP raw uint64_t bit-identity on all widths.
 */

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#elif defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC optimize("no-fast-math")
#endif

#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(_MSC_VER)
#include <intrin.h>
#include <immintrin.h>
#define FDRCERT_API __declspec(dllexport)
#else
#if defined(__x86_64__) || defined(_M_X64)
#include <immintrin.h>
#include <cpuid.h>
#endif
#define FDRCERT_API __attribute__((visibility("default")))
#endif

#if defined(__AVX512F__)
#define FDRCERT_COMPILED_AVX512F 1
#else
#define FDRCERT_COMPILED_AVX512F 0
#endif

/* Cached once-per-process CPUID + XGETBV check (never per-call __cpuid on Zen 5). */
static int g_avx512f_checked = 0;
static int g_avx512f_supported = 0;

FDRCERT_API int32_t fdrcert_abi_version(void) {
    return 10100; /* v1.1.0 */
}

FDRCERT_API int32_t fdrcert_compiled_with_avx512f(void) {
    return FDRCERT_COMPILED_AVX512F;
}

FDRCERT_API int32_t fdrcert_has_avx512f(void) {
    if (g_avx512f_checked) {
        return g_avx512f_supported;
    }
    int supported = 0;
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int cpu_info[4] = {0, 0, 0, 0};
    __cpuid(cpu_info, 0);
    int max_leaf = cpu_info[0];
    if (max_leaf >= 7) {
        __cpuid(cpu_info, 1);
        int osxsave = (cpu_info[2] & (1 << 27)) != 0;
        if (osxsave) {
            unsigned long long xcr0 = _xgetbv(0);
            /* XMM (bit 1), YMM (bit 2), OPMASK (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) */
            if ((xcr0 & 0xE6ULL) == 0xE6ULL) {
                int leaf7[4] = {0, 0, 0, 0};
                __cpuidex(leaf7, 7, 0);
                if ((leaf7[1] & (1 << 16)) != 0) {
                    supported = 1;
                }
            }
        }
    }
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
        if ((ecx & (1u << 27)) != 0u) {
            unsigned int xlo = 0, xhi = 0;
            __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
            if ((xlo & 0xE6u) == 0xE6u) {
                if (__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
                    if ((ebx & (1u << 16)) != 0u) {
                        supported = 1;
                    }
                }
            }
        }
    }
#endif
    g_avx512f_supported = supported;
    g_avx512f_checked = 1;
    return supported;
}

/* ============================================================================
 * 1. FD1 Batched Weighted-BH Step-Up Threshold Scan
 *
 * Layout (SoA for 0.0-ULP lane-independent parity):
 *   ratios_soa[i * batch + b] = sorted p_i / w_i for hypothesis rank i in [0, m), batch b in [0, batch)
 *   alpha > 0: target FDR level
 * Outputs:
 *   out_k[b]      = largest k in 1..m with m * ratios_soa[(k-1)*batch + b] <= alpha * k (0 if none)
 *   out_margin[b] = alpha * (k * k) - m * sum_{i=0}^{k-1} ratios_soa[i*batch + b]
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_wbh_stepup_batch_scalar(
    const double* ratios_soa,
    int32_t m,
    int32_t batch,
    double alpha,
    int32_t* out_k,
    double* out_margin
) {
    if (!ratios_soa || !out_k || !out_margin || m < 0 || batch < 0) {
        return -1;
    }
    double dm = (double)m;
    for (int32_t b = 0; b < batch; ++b) {
        int32_t best_k = 0;
        double running_sum = 0.0;
        double best_sum = 0.0;
        for (int32_t i = 0; i < m; ++i) {
            double r = ratios_soa[(size_t)i * (size_t)batch + (size_t)b];
            running_sum = running_sum + r;
            double dk = (double)(i + 1);
            double lhs = dm * r;
            double rhs = alpha * dk;
            if (lhs <= rhs) {
                best_k = i + 1;
                best_sum = running_sum;
            }
        }
        double d_best_k = (double)best_k;
        out_k[b] = best_k;
        out_margin[b] = (alpha * (d_best_k * d_best_k)) - (dm * best_sum);
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_wbh_stepup_batch_avx512(
    const double* ratios_soa,
    int32_t m,
    int32_t batch,
    double alpha,
    int32_t* out_k,
    double* out_margin
) {
    if (!ratios_soa || !out_k || !out_margin || m < 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vm = _mm512_set1_pd((double)m);
        __m512d valpha = _mm512_set1_pd(alpha);
        __m512d vzero = _mm512_setzero_pd();
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d vbest_k = vzero;
            __m512d vrun_sum = vzero;
            __m512d vbest_sum = vzero;
            for (int32_t i = 0; i < m; ++i) {
                const double* row = ratios_soa + (size_t)i * (size_t)batch + (size_t)b;
                __m512d vr = _mm512_maskz_loadu_pd(lane_mask, row);
                vrun_sum = _mm512_add_pd(vrun_sum, vr);
                __m512d vk = _mm512_set1_pd((double)(i + 1));
                __m512d vlhs = _mm512_mul_pd(vm, vr);
                __m512d vrhs = _mm512_mul_pd(valpha, vk);
                __mmask8 cmp = _mm512_mask_cmp_pd_mask(lane_mask, vlhs, vrhs, _CMP_LE_OQ);
                vbest_k = _mm512_mask_blend_pd(cmp, vbest_k, vk);
                vbest_sum = _mm512_mask_blend_pd(cmp, vbest_sum, vrun_sum);
            }
            __m512d vk2 = _mm512_mul_pd(vbest_k, vbest_k);
            __m512d vterm1 = _mm512_mul_pd(valpha, vk2);
            __m512d vterm2 = _mm512_mul_pd(vm, vbest_sum);
            __m512d vmargin = _mm512_sub_pd(vterm1, vterm2);
            _mm512_mask_storeu_pd(out_margin + b, lane_mask, vmargin);
            double tmp_k[8];
            _mm512_storeu_pd(tmp_k, vbest_k);
            int32_t lim = (rem >= 8) ? 8 : rem;
            for (int32_t lane = 0; lane < lim; ++lane) {
                out_k[b + lane] = (int32_t)tmp_k[lane];
            }
        }
        return 0;
    }
#endif
    return fdrcert_wbh_stepup_batch_scalar(ratios_soa, m, batch, alpha, out_k, out_margin);
}

/* ============================================================================
 * 2. FD2 Batched Support-Line (SL) Argmin Sweep (`Eq. 4`)
 *
 * For each batch item b in [0, batch):
 *   obj_0 = 0.0, obj_k = m * p_soa[(k-1)*batch + b] - alpha * k   (k = 1..m)
 *   R_SL  = max argmin_{k in 0..m} obj_k   (<= tie-breaking)
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_sl_argmin_batch_scalar(
    const double* p_sorted_soa,
    int32_t m,
    int32_t batch,
    double alpha,
    int32_t* out_r_sl,
    double* out_min_obj
) {
    if (!p_sorted_soa || !out_r_sl || !out_min_obj || m < 0 || batch < 0) {
        return -1;
    }
    double dm = (double)m;
    for (int32_t b = 0; b < batch; ++b) {
        int32_t best_r = 0;
        double best_obj = 0.0;
        for (int32_t i = 0; i < m; ++i) {
            double p = p_sorted_soa[(size_t)i * (size_t)batch + (size_t)b];
            double dk = (double)(i + 1);
            double obj = (dm * p) - (alpha * dk);
            if (obj <= best_obj) {
                best_obj = obj;
                best_r = i + 1;
            }
        }
        out_r_sl[b] = best_r;
        out_min_obj[b] = best_obj;
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_sl_argmin_batch_avx512(
    const double* p_sorted_soa,
    int32_t m,
    int32_t batch,
    double alpha,
    int32_t* out_r_sl,
    double* out_min_obj
) {
    if (!p_sorted_soa || !out_r_sl || !out_min_obj || m < 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vm = _mm512_set1_pd((double)m);
        __m512d valpha = _mm512_set1_pd(alpha);
        __m512d vzero = _mm512_setzero_pd();
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d vbest_r = vzero;
            __m512d vbest_obj = vzero;
            for (int32_t i = 0; i < m; ++i) {
                const double* row = p_sorted_soa + (size_t)i * (size_t)batch + (size_t)b;
                __m512d vp = _mm512_maskz_loadu_pd(lane_mask, row);
                __m512d vk = _mm512_set1_pd((double)(i + 1));
                __m512d vmp = _mm512_mul_pd(vm, vp);
                __m512d vak = _mm512_mul_pd(valpha, vk);
                __m512d vobj = _mm512_sub_pd(vmp, vak);
                __mmask8 cmp = _mm512_mask_cmp_pd_mask(lane_mask, vobj, vbest_obj, _CMP_LE_OQ);
                vbest_obj = _mm512_mask_blend_pd(cmp, vbest_obj, vobj);
                vbest_r = _mm512_mask_blend_pd(cmp, vbest_r, vk);
            }
            _mm512_mask_storeu_pd(out_min_obj + b, lane_mask, vbest_obj);
            double tmp_r[8];
            _mm512_storeu_pd(tmp_r, vbest_r);
            int32_t lim = (rem >= 8) ? 8 : rem;
            for (int32_t lane = 0; lane < lim; ++lane) {
                out_r_sl[b + lane] = (int32_t)tmp_r[lane];
            }
        }
        return 0;
    }
#endif
    return fdrcert_sl_argmin_batch_scalar(p_sorted_soa, m, batch, alpha, out_r_sl, out_min_obj);
}

/* ============================================================================
 * 3. FD3 Batched Ordered Fallback & Harmonic Pass (`Proc. 3–4`)
 *
 * For each batch item b in [0, batch):
 *   carry = 0.0, spent = 0.0
 *   for i = 0..m-1:
 *     L_i = (alpha_vec[b] * w_soa[i*batch + b]) + carry
 *     L_harm_i = L_i / c_factors[i]
 *     if d_soa[i*batch + b] != 0: carry = L_i
 *     else: spent = spent + L_i; carry = 0.0
 *   out_spent[b] = spent + carry
 *   out_max_level[b] = max_i L_i
 *   out_sum_harm[b] = sum_i L_harm_i
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_fallback_harmonic_batch_scalar(
    const double* w_soa,
    const uint8_t* d_soa,
    const double* alpha_vec,
    const double* c_factors,
    int32_t m,
    int32_t batch,
    double* out_spent,
    double* out_max_level,
    double* out_sum_harm
) {
    if (!w_soa || !d_soa || !alpha_vec || !c_factors || !out_spent || !out_max_level || !out_sum_harm || m < 0 || batch < 0) {
        return -1;
    }
    for (int32_t b = 0; b < batch; ++b) {
        double alpha = alpha_vec[b];
        double carry = 0.0;
        double spent = 0.0;
        double max_lvl = 0.0;
        double sum_harm = 0.0;
        for (int32_t i = 0; i < m; ++i) {
            size_t idx = (size_t)i * (size_t)batch + (size_t)b;
            double w = w_soa[idx];
            double lvl = (alpha * w) + carry;
            if (lvl > max_lvl) {
                max_lvl = lvl;
            }
            sum_harm = sum_harm + (lvl / c_factors[i]);
            if (d_soa[idx] != 0u) {
                carry = lvl;
            } else {
                spent = spent + lvl;
                carry = 0.0;
            }
        }
        out_spent[b] = spent + carry;
        out_max_level[b] = max_lvl;
        out_sum_harm[b] = sum_harm;
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_fallback_harmonic_batch_avx512(
    const double* w_soa,
    const uint8_t* d_soa,
    const double* alpha_vec,
    const double* c_factors,
    int32_t m,
    int32_t batch,
    double* out_spent,
    double* out_max_level,
    double* out_sum_harm
) {
    if (!w_soa || !d_soa || !alpha_vec || !c_factors || !out_spent || !out_max_level || !out_sum_harm || m < 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vzero = _mm512_setzero_pd();
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            int32_t lim = (rem >= 8) ? 8 : rem;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d valpha = _mm512_maskz_loadu_pd(lane_mask, alpha_vec + b);
            __m512d vcarry = vzero;
            __m512d vspent = vzero;
            __m512d vmax_lvl = vzero;
            __m512d vsum_harm = vzero;
            for (int32_t i = 0; i < m; ++i) {
                size_t row_off = (size_t)i * (size_t)batch + (size_t)b;
                __m512d vw = _mm512_maskz_loadu_pd(lane_mask, w_soa + row_off);
                __m512d vaw = _mm512_mul_pd(valpha, vw);
                __m512d vlvl = _mm512_add_pd(vaw, vcarry);
                __mmask8 gt = _mm512_mask_cmp_pd_mask(lane_mask, vlvl, vmax_lvl, _CMP_GT_OQ);
                vmax_lvl = _mm512_mask_blend_pd(gt, vmax_lvl, vlvl);
                __m512d vc = _mm512_set1_pd(c_factors[i]);
                __m512d vhlvl = _mm512_div_pd(vlvl, vc);
                vsum_harm = _mm512_add_pd(vsum_harm, vhlvl);
                /* Pack 8 decision bytes into an 8-bit mask via branchless SSE2 movemask */
                __mmask8 dmask;
                if (rem >= 8) {
                    __m128i vd = _mm_loadl_epi64((const __m128i*)(d_soa + row_off));
                    __m128i vz = _mm_setzero_si128();
                    int zmask = _mm_movemask_epi8(_mm_cmpeq_epi8(vd, vz));
                    dmask = (__mmask8)((~zmask) & 0xFF);
                } else {
                    unsigned int dmask_u = 0u;
                    const uint8_t* drow = d_soa + row_off;
                    for (int32_t lane = 0; lane < lim; ++lane) {
                        if (drow[lane] != 0u) {
                            dmask_u |= (1u << lane);
                        }
                    }
                    dmask = (__mmask8)dmask_u;
                }
                __mmask8 not_dmask = (__mmask8)(lane_mask & (~dmask));
                vspent = _mm512_mask_add_pd(vspent, not_dmask, vspent, vlvl);
                vcarry = _mm512_mask_blend_pd(dmask, vzero, vlvl);
            }
            __m512d vtot_spent = _mm512_add_pd(vspent, vcarry);
            _mm512_mask_storeu_pd(out_spent + b, lane_mask, vtot_spent);
            _mm512_mask_storeu_pd(out_max_level + b, lane_mask, vmax_lvl);
            _mm512_mask_storeu_pd(out_sum_harm + b, lane_mask, vsum_harm);
        }
        return 0;
    }
#endif
    return fdrcert_fallback_harmonic_batch_scalar(
        w_soa, d_soa, alpha_vec, c_factors, m, batch, out_spent, out_max_level, out_sum_harm
    );
}

/* ============================================================================
 * 4. FD5 Batched TV-Ball Clipped Likelihood Inner Products (`Thm. 2.2`)
 *
 * For each batch item b in [0, batch):
 *   acc = 0.0
 *   for i = 0..d-1:
 *     e_i = min(max(lr_soa[i*batch + b], a_vec[b]), b_vec[b])
 *     acc = acc + (r_soa[i*batch + b] * e_i)
 *   out_exp[b]      = acc
 *   out_headroom[b] = 1.0 - acc
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_tv_ripr_dot_batch_scalar(
    const double* r_soa,
    const double* lr_soa,
    const double* a_vec,
    const double* b_vec,
    int32_t d,
    int32_t batch,
    double* out_exp,
    double* out_headroom
) {
    if (!r_soa || !lr_soa || !a_vec || !b_vec || !out_exp || !out_headroom || d < 0 || batch < 0) {
        return -1;
    }
    for (int32_t b = 0; b < batch; ++b) {
        double lo = a_vec[b];
        double hi = b_vec[b];
        double acc = 0.0;
        for (int32_t i = 0; i < d; ++i) {
            size_t idx = (size_t)i * (size_t)batch + (size_t)b;
            double e = lr_soa[idx];
            if (e < lo) {
                e = lo;
            }
            if (e > hi) {
                e = hi;
            }
            acc = acc + (r_soa[idx] * e);
        }
        out_exp[b] = acc;
        out_headroom[b] = 1.0 - acc;
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_tv_ripr_dot_batch_avx512(
    const double* r_soa,
    const double* lr_soa,
    const double* a_vec,
    const double* b_vec,
    int32_t d,
    int32_t batch,
    double* out_exp,
    double* out_headroom
) {
    if (!r_soa || !lr_soa || !a_vec || !b_vec || !out_exp || !out_headroom || d < 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vzero = _mm512_setzero_pd();
        __m512d vone = _mm512_set1_pd(1.0);
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d vlo = _mm512_maskz_loadu_pd(lane_mask, a_vec + b);
            __m512d vhi = _mm512_maskz_loadu_pd(lane_mask, b_vec + b);
            __m512d vacc = vzero;
            for (int32_t i = 0; i < d; ++i) {
                size_t row_off = (size_t)i * (size_t)batch + (size_t)b;
                __m512d vr = _mm512_maskz_loadu_pd(lane_mask, r_soa + row_off);
                __m512d vlr = _mm512_maskz_loadu_pd(lane_mask, lr_soa + row_off);
                __mmask8 lt_lo = _mm512_mask_cmp_pd_mask(lane_mask, vlr, vlo, _CMP_LT_OQ);
                __m512d ve = _mm512_mask_blend_pd(lt_lo, vlr, vlo);
                __mmask8 gt_hi = _mm512_mask_cmp_pd_mask(lane_mask, ve, vhi, _CMP_GT_OQ);
                ve = _mm512_mask_blend_pd(gt_hi, ve, vhi);
                __m512d vprod = _mm512_mul_pd(vr, ve);
                vacc = _mm512_add_pd(vacc, vprod);
            }
            __m512d vheadroom = _mm512_sub_pd(vone, vacc);
            _mm512_mask_storeu_pd(out_exp + b, lane_mask, vacc);
            _mm512_mask_storeu_pd(out_headroom + b, lane_mask, vheadroom);
        }
        return 0;
    }
#endif
    return fdrcert_tv_ripr_dot_batch_scalar(
        r_soa, lr_soa, a_vec, b_vec, d, batch, out_exp, out_headroom
    );
}

/* ============================================================================
 * 5. Exact Cleared-Denominator int64_t Rational Vector Helpers (Zero-Float)
 *
 * Used for 4-way bit-exact parity over Lean golden vectors (Lean <-> C11 AVX-512F
 * <-> C11 Scalar <-> Python Fraction): exact integer dot-product and weighted-sum
 * checks over common denominators.
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_exact_dot_i64_scalar(
    const int64_t* a,
    const int64_t* b,
    int32_t n,
    int64_t* out_sum
) {
    if (!out_sum || n < 0 || (n > 0 && (!a || !b))) {
        return -1;
    }
    int64_t acc = 0;
    for (int32_t i = 0; i < n; ++i) {
        acc += a[i] * b[i];
    }
    *out_sum = acc;
    return 0;
}

FDRCERT_API int32_t fdrcert_exact_dot_i64_avx512(
    const int64_t* a,
    const int64_t* b,
    int32_t n,
    int64_t* out_sum
) {
    if (!out_sum || n < 0 || (n > 0 && (!a || !b))) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        /* Note: pure AVX-512F (avoid AVX-512DQ-only _mm512_mullo_epi64).
         * Compute exact 64-bit products via AVX-512F 32x32->64 unsigned/signed decomposition
         * for full 64-bit exact integer parity across all AVX-512F CPUs. */
        int64_t acc = 0;
        int32_t i = 0;
        __m512i vmask32 = _mm512_set1_epi64(0xFFFFFFFFLL);
        for (; i < n; i += 8) {
            int32_t rem = n - i;
            __mmask8 m = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512i va = _mm512_maskz_loadu_epi64(m, a + i);
            __m512i vb = _mm512_maskz_loadu_epi64(m, b + i);
            __m512i va_lo = _mm512_and_si512(va, vmask32);
            __m512i vb_lo = _mm512_and_si512(vb, vmask32);
            __m512i va_hi = _mm512_srli_epi64(va, 32);
            __m512i vb_hi = _mm512_srli_epi64(vb, 32);
            __m512i p_ll = _mm512_mul_epu32(va_lo, vb_lo);
            __m512i p_lh = _mm512_slli_epi64(_mm512_mul_epu32(va_lo, vb_hi), 32);
            __m512i p_hl = _mm512_slli_epi64(_mm512_mul_epu32(va_hi, vb_lo), 32);
            __m512i prod = _mm512_add_epi64(p_ll, _mm512_add_epi64(p_lh, p_hl));
            int64_t lanes[8];
            _mm512_storeu_si512((void*)lanes, prod);
            int32_t lim = (rem >= 8) ? 8 : rem;
            for (int32_t k = 0; k < lim; ++k) {
                acc += lanes[k];
            }
        }
        *out_sum = acc;
        return 0;
    }
#endif
    return fdrcert_exact_dot_i64_scalar(a, b, n, out_sum);
}

/* ============================================================================
 * 6. FD6 Batched Top-K ETD@K, Shortlist-FDR & Singleton-Rescue 2D Pareto Gate
 *
 * Layout (SoA, shape (k, batch)):
 *   probs_soa[i * batch + b] = calibrated probability p_i in [0, 1]
 * Outputs (length batch):
 *   out_etd[b]  = sum_{i=0}^{k-1} probs_soa[i * batch + b]
 *   out_fdr[b]  = 1.0 - (out_etd[b] / (double)k)
 *   out_pmax[b] = max_{i=0}^{k-1} probs_soa[i * batch + b]
 *   out_gate[b] = bit0: retain (etd >= tau_etd || pmax >= tau_max)
 *                 bit1: singleton_rescue (!(etd >= tau_etd) && pmax >= tau_max)
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_fd6_etd_pareto_batch_scalar(
    const double* probs_soa,
    int32_t k,
    int32_t batch,
    double tau_etd,
    double tau_max,
    double* out_etd,
    double* out_fdr,
    double* out_pmax,
    uint8_t* out_gate
) {
    if (!probs_soa || !out_etd || !out_fdr || !out_pmax || !out_gate || k <= 0 || batch < 0) {
        return -1;
    }
    double dk = (double)k;
    for (int32_t b = 0; b < batch; ++b) {
        double p0 = probs_soa[(size_t)b];
        double etd = p0;
        double pmax = p0;
        for (int32_t i = 1; i < k; ++i) {
            double p = probs_soa[(size_t)i * (size_t)batch + (size_t)b];
            etd = etd + p;
            if (p > pmax) {
                pmax = p;
            }
        }
        double fdr = 1.0 - (etd / dk);
        int etd_ok = (etd >= tau_etd) ? 1 : 0;
        int max_ok = (pmax >= tau_max) ? 1 : 0;
        uint8_t gate = (uint8_t)(((etd_ok || max_ok) ? 1u : 0u) | ((!etd_ok && max_ok) ? 2u : 0u));
        out_etd[b] = etd;
        out_fdr[b] = fdr;
        out_pmax[b] = pmax;
        out_gate[b] = gate;
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_fd6_etd_pareto_batch_avx512(
    const double* probs_soa,
    int32_t k,
    int32_t batch,
    double tau_etd,
    double tau_max,
    double* out_etd,
    double* out_fdr,
    double* out_pmax,
    uint8_t* out_gate
) {
    if (!probs_soa || !out_etd || !out_fdr || !out_pmax || !out_gate || k <= 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vdk = _mm512_set1_pd((double)k);
        __m512d vone = _mm512_set1_pd(1.0);
        __m512d vtau_etd = _mm512_set1_pd(tau_etd);
        __m512d vtau_max = _mm512_set1_pd(tau_max);
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            int32_t lim = (rem >= 8) ? 8 : rem;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d vp0 = _mm512_maskz_loadu_pd(lane_mask, probs_soa + (size_t)b);
            __m512d vetd = vp0;
            __m512d vpmax = vp0;
            for (int32_t i = 1; i < k; ++i) {
                const double* row = probs_soa + (size_t)i * (size_t)batch + (size_t)b;
                __m512d vp = _mm512_maskz_loadu_pd(lane_mask, row);
                vetd = _mm512_add_pd(vetd, vp);
                __mmask8 gt = _mm512_mask_cmp_pd_mask(lane_mask, vp, vpmax, _CMP_GT_OQ);
                vpmax = _mm512_mask_blend_pd(gt, vpmax, vp);
            }
            __m512d vratio = _mm512_div_pd(vetd, vdk);
            __m512d vfdr = _mm512_sub_pd(vone, vratio);
            _mm512_mask_storeu_pd(out_etd + b, lane_mask, vetd);
            _mm512_mask_storeu_pd(out_fdr + b, lane_mask, vfdr);
            _mm512_mask_storeu_pd(out_pmax + b, lane_mask, vpmax);
            unsigned int etd_ok = (unsigned int)_mm512_mask_cmp_pd_mask(lane_mask, vetd, vtau_etd, _CMP_GE_OQ);
            unsigned int max_ok = (unsigned int)_mm512_mask_cmp_pd_mask(lane_mask, vpmax, vtau_max, _CMP_GE_OQ);
            for (int32_t lane = 0; lane < lim; ++lane) {
                unsigned int bit = 1u << lane;
                unsigned int e_bit = (etd_ok & bit) ? 1u : 0u;
                unsigned int m_bit = (max_ok & bit) ? 1u : 0u;
                out_gate[b + lane] = (uint8_t)(((e_bit || m_bit) ? 1u : 0u) | ((!e_bit && m_bit) ? 2u : 0u));
            }
        }
        return 0;
    }
#endif
    return fdrcert_fd6_etd_pareto_batch_scalar(
        probs_soa, k, batch, tau_etd, tau_max, out_etd, out_fdr, out_pmax, out_gate
    );
}

/* ============================================================================
 * 7. FD7 Batched Bayes Prior-Odds Transport & Bounded Soft Additive Reranking
 *
 * Layout (SoA, shape (m, batch)):
 *   probs_soa[i*batch + b]       = calibrated base probability p in [0, 1]
 *   base_logits_soa[i*batch + b] = base logit score
 *   ctx_delta_soa[i*batch + b]   = contextual additive logit offset
 *   odds_ratio_vec[b]            = Bayes prior-odds multiplier r > 0
 *   max_abs_delta                = symmetric clamp bound B >= 0
 * Outputs (SoA, shape (m, batch)):
 *   out_shifted_probs_soa[idx]   = (p * r) / ((p * r) + (1.0 - p))
 *   out_reranked_logits_soa[idx] = base + clamp(delta, -B, +B)
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_fd7_prior_odds_rerank_batch_scalar(
    const double* probs_soa,
    const double* base_logits_soa,
    const double* ctx_delta_soa,
    const double* odds_ratio_vec,
    double max_abs_delta,
    int32_t m,
    int32_t batch,
    double* out_shifted_probs_soa,
    double* out_reranked_logits_soa
) {
    if (!probs_soa || !base_logits_soa || !ctx_delta_soa || !odds_ratio_vec ||
        !out_shifted_probs_soa || !out_reranked_logits_soa ||
        m < 0 || batch < 0 || max_abs_delta < 0.0) {
        return -1;
    }
    double neg_bound = -max_abs_delta;
    for (int32_t i = 0; i < m; ++i) {
        size_t row = (size_t)i * (size_t)batch;
        const double* p_row = probs_soa + row;
        const double* b_row = base_logits_soa + row;
        const double* d_row = ctx_delta_soa + row;
        double* out_p_row = out_shifted_probs_soa + row;
        double* out_l_row = out_reranked_logits_soa + row;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#elif defined(__clang__)
#pragma clang loop vectorize(disable)
#endif
        for (int32_t b = 0; b < batch; ++b) {
            double p = p_row[b];
            double r = odds_ratio_vec[b];
            double pr = p * r;
            double one_minus_p = 1.0 - p;
            double denom = pr + one_minus_p;
            out_p_row[b] = pr / denom;
            double d = d_row[b];
            if (d < neg_bound) {
                d = neg_bound;
            }
            if (d > max_abs_delta) {
                d = max_abs_delta;
            }
            out_l_row[b] = b_row[b] + d;
        }
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_fd7_prior_odds_rerank_batch_avx512(
    const double* probs_soa,
    const double* base_logits_soa,
    const double* ctx_delta_soa,
    const double* odds_ratio_vec,
    double max_abs_delta,
    int32_t m,
    int32_t batch,
    double* out_shifted_probs_soa,
    double* out_reranked_logits_soa
) {
    if (!probs_soa || !base_logits_soa || !ctx_delta_soa || !odds_ratio_vec ||
        !out_shifted_probs_soa || !out_reranked_logits_soa ||
        m < 0 || batch < 0 || max_abs_delta < 0.0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vone = _mm512_set1_pd(1.0);
        __m512d vhi = _mm512_set1_pd(max_abs_delta);
        __m512d vlo = _mm512_set1_pd(-max_abs_delta);
        for (int32_t i = 0; i < m; ++i) {
            size_t row = (size_t)i * (size_t)batch;
            const double* p_row = probs_soa + row;
            const double* b_row = base_logits_soa + row;
            const double* d_row = ctx_delta_soa + row;
            double* out_p_row = out_shifted_probs_soa + row;
            double* out_l_row = out_reranked_logits_soa + row;
            for (int32_t b = 0; b < batch; b += 8) {
                int32_t rem = batch - b;
                __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
                __m512d vr = _mm512_maskz_loadu_pd(lane_mask, odds_ratio_vec + b);
                __m512d vp = _mm512_maskz_loadu_pd(lane_mask, p_row + b);
                __m512d vpr = _mm512_mul_pd(vp, vr);
                __m512d v1mp = _mm512_sub_pd(vone, vp);
                __m512d vden = _mm512_add_pd(vpr, v1mp);
                __m512d vshifted = _mm512_div_pd(vpr, vden);
                _mm512_mask_storeu_pd(out_p_row + b, lane_mask, vshifted);

                __m512d vbase = _mm512_maskz_loadu_pd(lane_mask, b_row + b);
                __m512d vd = _mm512_maskz_loadu_pd(lane_mask, d_row + b);
                __mmask8 lt_lo = _mm512_mask_cmp_pd_mask(lane_mask, vd, vlo, _CMP_LT_OQ);
                vd = _mm512_mask_blend_pd(lt_lo, vd, vlo);
                __mmask8 gt_hi = _mm512_mask_cmp_pd_mask(lane_mask, vd, vhi, _CMP_GT_OQ);
                vd = _mm512_mask_blend_pd(gt_hi, vd, vhi);
                __m512d vrerank = _mm512_add_pd(vbase, vd);
                _mm512_mask_storeu_pd(out_l_row + b, lane_mask, vrerank);
            }
        }
        return 0;
    }
#endif
    return fdrcert_fd7_prior_odds_rerank_batch_scalar(
        probs_soa, base_logits_soa, ctx_delta_soa, odds_ratio_vec, max_abs_delta,
        m, batch, out_shifted_probs_soa, out_reranked_logits_soa
    );
}

/* ============================================================================
 * 8. FD8 Batched 2-Stage Benjamini-Bogomolov Hierarchical Stage-2 BH Sweep
 *
 * Layout (SoA, shape (m_g, batch)):
 *   p_sorted_soa[i*batch + b] = sorted within-family p-values
 *   r_sel_vec[b]              = selected family count R_sel (1 <= R_sel <= M)
 *   m_fam_vec[b]              = total family count M (> 0)
 *   q                         = target selective FDR level in (0, 1)
 * Outputs (length batch):
 *   out_q_eff[b]       = (q * (double)r_sel_vec[b]) / (double)m_fam_vec[b]
 *   out_k_rej[b]       = largest k in 1..m_g with m_g * p_{(k)} <= k * out_q_eff[b]
 *   out_last_thresh[b] = ((double)out_k_rej[b] * out_q_eff[b]) / (double)m_g
 * ============================================================================ */

FDRCERT_API int32_t fdrcert_fd8_bb_stage2_batch_scalar(
    const double* p_sorted_soa,
    const int32_t* r_sel_vec,
    const int32_t* m_fam_vec,
    int32_t m_g,
    int32_t batch,
    double q,
    double* out_q_eff,
    int32_t* out_k_rej,
    double* out_last_thresh
) {
    if (!p_sorted_soa || !r_sel_vec || !m_fam_vec || !out_q_eff || !out_k_rej || !out_last_thresh ||
        m_g <= 0 || batch < 0) {
        return -1;
    }
    double dmg = (double)m_g;
    for (int32_t b = 0; b < batch; ++b) {
        double q_eff = (q * (double)r_sel_vec[b]) / (double)m_fam_vec[b];
        int32_t best_k = 0;
        for (int32_t i = 0; i < m_g; ++i) {
            double p = p_sorted_soa[(size_t)i * (size_t)batch + (size_t)b];
            double dk = (double)(i + 1);
            if ((dmg * p) <= (dk * q_eff)) {
                best_k = i + 1;
            }
        }
        out_q_eff[b] = q_eff;
        out_k_rej[b] = best_k;
        out_last_thresh[b] = ((double)best_k * q_eff) / dmg;
    }
    return 0;
}

FDRCERT_API int32_t fdrcert_fd8_bb_stage2_batch_avx512(
    const double* p_sorted_soa,
    const int32_t* r_sel_vec,
    const int32_t* m_fam_vec,
    int32_t m_g,
    int32_t batch,
    double q,
    double* out_q_eff,
    int32_t* out_k_rej,
    double* out_last_thresh
) {
    if (!p_sorted_soa || !r_sel_vec || !m_fam_vec || !out_q_eff || !out_k_rej || !out_last_thresh ||
        m_g <= 0 || batch < 0) {
        return -1;
    }
#if FDRCERT_COMPILED_AVX512F
    if (fdrcert_has_avx512f()) {
        __m512d vmg = _mm512_set1_pd((double)m_g);
        __m512d vq = _mm512_set1_pd(q);
        __m512d vzero = _mm512_setzero_pd();
        for (int32_t b = 0; b < batch; b += 8) {
            int32_t rem = batch - b;
            int32_t lim = (rem >= 8) ? 8 : rem;
            __mmask8 lane_mask = (rem >= 8) ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
            __m512d vr_sel;
            __m512d vm_fam;
            if (rem >= 8) {
                vr_sel = _mm512_cvtepi32_pd(_mm256_loadu_si256((const __m256i*)(r_sel_vec + b)));
                vm_fam = _mm512_cvtepi32_pd(_mm256_loadu_si256((const __m256i*)(m_fam_vec + b)));
            } else {
                int32_t tmp_r[8] = {0, 0, 0, 0, 0, 0, 0, 0};
                int32_t tmp_m[8] = {1, 1, 1, 1, 1, 1, 1, 1};
                for (int32_t lane = 0; lane < lim; ++lane) {
                    tmp_r[lane] = r_sel_vec[b + lane];
                    tmp_m[lane] = m_fam_vec[b + lane];
                }
                vr_sel = _mm512_cvtepi32_pd(_mm256_loadu_si256((const __m256i*)tmp_r));
                vm_fam = _mm512_cvtepi32_pd(_mm256_loadu_si256((const __m256i*)tmp_m));
            }
            __m512d vq_eff = _mm512_div_pd(_mm512_mul_pd(vq, vr_sel), vm_fam);
            __m512d vbest_k = vzero;
            for (int32_t i = 0; i < m_g; ++i) {
                const double* row = p_sorted_soa + (size_t)i * (size_t)batch + (size_t)b;
                __m512d vp = _mm512_maskz_loadu_pd(lane_mask, row);
                __m512d vk = _mm512_set1_pd((double)(i + 1));
                __m512d vlhs = _mm512_mul_pd(vmg, vp);
                __m512d vrhs = _mm512_mul_pd(vk, vq_eff);
                __mmask8 cmp = _mm512_mask_cmp_pd_mask(lane_mask, vlhs, vrhs, _CMP_LE_OQ);
                vbest_k = _mm512_mask_blend_pd(cmp, vbest_k, vk);
            }
            __m512d vlast_t = _mm512_div_pd(_mm512_mul_pd(vbest_k, vq_eff), vmg);
            _mm512_mask_storeu_pd(out_q_eff + b, lane_mask, vq_eff);
            _mm512_mask_storeu_pd(out_last_thresh + b, lane_mask, vlast_t);
            double tmp_k[8];
            _mm512_storeu_pd(tmp_k, vbest_k);
            for (int32_t lane = 0; lane < lim; ++lane) {
                out_k_rej[b + lane] = (int32_t)tmp_k[lane];
            }
        }
        return 0;
    }
#endif
    return fdrcert_fd8_bb_stage2_batch_scalar(
        p_sorted_soa, r_sel_vec, m_fam_vec, m_g, batch, q, out_q_eff, out_k_rej, out_last_thresh
    );
}

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
