"""ctypes ABI bridge to zero-dep `artifacts/fdrcert_avx512.dll` + 0.0-ULP scalar parity guard.

Provides:
  - Batched FP64 SIMD screening wrappers (`avx512` and `scalar` backends) with raw uint64 bit-parity check
  - Exact cleared-denominator int64 dot-product wrapper (`avx512` and `scalar`) for 4-way exact parity
    over all Lean 4.37.0 golden vectors
"""

from __future__ import annotations

import ctypes
import math
import os
import sys
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any, Literal

import numpy as np

from fdrcert.ir import (
    FD1aCert,
    FD1bCert,
    FD2aCert,
    FD2bCert,
    FD3aCert,
    FD3bCert,
    FD4aCert,
    FD4bCert,
    FD5aCert,
    FD5bCert,
    FD6aCert,
    FD6bCert,
    FD7aCert,
    FD7bCert,
    FD8aCert,
    FD8bCert,
    parse_pillar_payload,
)
from fdrcert.rat_q import harmonic_q, is_non_decreasing_q, zip_sub_q
from fdrcert.shortlist_etd import max_list_q

BackendKind = Literal["avx512", "scalar"]

_REPO_ROOT = Path(__file__).resolve().parents[2]


def _resolve_default_lib_path() -> Path:
    env_override = os.environ.get("FDRCERT_NATIVE_LIB", "").strip()
    if env_override:
        return Path(env_override)
    if sys.platform == "win32":
        names = ("fdrcert_avx512.dll",)
    elif sys.platform == "darwin":
        names = ("libfdrcert_avx512.dylib", "libfdrcert_avx512.so")
    else:
        names = ("libfdrcert_avx512.so", "fdrcert_avx512.dll")
    candidates: list[Path] = []
    for base in (_REPO_ROOT / "artifacts" / "build", _REPO_ROOT / "artifacts"):
        for name in names:
            candidates.append(base / name)
    for cand in candidates:
        if cand.is_file():
            return cand
    return candidates[0]


_C_DOUBLE_P = ctypes.POINTER(ctypes.c_double)
_C_INT32_P = ctypes.POINTER(ctypes.c_int32)
_C_INT64_P = ctypes.POINTER(ctypes.c_int64)
_C_UINT8_P = ctypes.POINTER(ctypes.c_uint8)


class AVX512BridgeError(RuntimeError):
    """Raised when the native DLL fails to load or returns a non-zero error code."""


class FDRCertNativeBridge:
    """Typed ctypes interface to `fdrcert_avx512.dll`."""

    def __init__(self, dll_path: Path | str | None = None) -> None:
        self.dll_path = Path(dll_path) if dll_path is not None else _resolve_default_lib_path()
        if not self.dll_path.is_file():
            raise AVX512BridgeError(
                f"Native library not found: {self.dll_path} "
                "(build via c/build_native.ps1 on Windows or c/build_native.sh on Linux/macOS)"
            )
        self._lib = ctypes.CDLL(str(self.dll_path))
        self._bind_signatures()

    def _bind_signatures(self) -> None:
        lib = self._lib
        lib.fdrcert_abi_version.argtypes = []
        lib.fdrcert_abi_version.restype = ctypes.c_int32

        lib.fdrcert_compiled_with_avx512f.argtypes = []
        lib.fdrcert_compiled_with_avx512f.restype = ctypes.c_int32

        lib.fdrcert_has_avx512f.argtypes = []
        lib.fdrcert_has_avx512f.restype = ctypes.c_int32

        for suffix in ("scalar", "avx512"):
            fn_wbh = getattr(lib, f"fdrcert_wbh_stepup_batch_{suffix}")
            fn_wbh.argtypes = [
                _C_DOUBLE_P,
                ctypes.c_int32,
                ctypes.c_int32,
                ctypes.c_double,
                _C_INT32_P,
                _C_DOUBLE_P,
            ]
            fn_wbh.restype = ctypes.c_int32

            fn_sl = getattr(lib, f"fdrcert_sl_argmin_batch_{suffix}")
            fn_sl.argtypes = [
                _C_DOUBLE_P,
                ctypes.c_int32,
                ctypes.c_int32,
                ctypes.c_double,
                _C_INT32_P,
                _C_DOUBLE_P,
            ]
            fn_sl.restype = ctypes.c_int32

            fn_fb = getattr(lib, f"fdrcert_fallback_harmonic_batch_{suffix}")
            fn_fb.argtypes = [
                _C_DOUBLE_P,
                _C_UINT8_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                ctypes.c_int32,
                ctypes.c_int32,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
            ]
            fn_fb.restype = ctypes.c_int32

            fn_tv = getattr(lib, f"fdrcert_tv_ripr_dot_batch_{suffix}")
            fn_tv.argtypes = [
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                ctypes.c_int32,
                ctypes.c_int32,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
            ]
            fn_tv.restype = ctypes.c_int32

            fn_dot = getattr(lib, f"fdrcert_exact_dot_i64_{suffix}")
            fn_dot.argtypes = [_C_INT64_P, _C_INT64_P, ctypes.c_int32, _C_INT64_P]
            fn_dot.restype = ctypes.c_int32

            fn_fd6 = getattr(lib, f"fdrcert_fd6_etd_pareto_batch_{suffix}")
            fn_fd6.argtypes = [
                _C_DOUBLE_P,
                ctypes.c_int32,
                ctypes.c_int32,
                ctypes.c_double,
                ctypes.c_double,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_UINT8_P,
            ]
            fn_fd6.restype = ctypes.c_int32

            fn_fd7 = getattr(lib, f"fdrcert_fd7_prior_odds_rerank_batch_{suffix}")
            fn_fd7.argtypes = [
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
                ctypes.c_double,
                ctypes.c_int32,
                ctypes.c_int32,
                _C_DOUBLE_P,
                _C_DOUBLE_P,
            ]
            fn_fd7.restype = ctypes.c_int32

            fn_fd8 = getattr(lib, f"fdrcert_fd8_bb_stage2_batch_{suffix}")
            fn_fd8.argtypes = [
                _C_DOUBLE_P,
                _C_INT32_P,
                _C_INT32_P,
                ctypes.c_int32,
                ctypes.c_int32,
                ctypes.c_double,
                _C_DOUBLE_P,
                _C_INT32_P,
                _C_DOUBLE_P,
            ]
            fn_fd8.restype = ctypes.c_int32

    @property
    def abi_version(self) -> int:
        return int(self._lib.fdrcert_abi_version())

    @property
    def compiled_with_avx512f(self) -> bool:
        return bool(self._lib.fdrcert_compiled_with_avx512f())

    @property
    def has_avx512f(self) -> bool:
        return bool(self._lib.fdrcert_has_avx512f())

    def wbh_stepup_batch(
        self,
        ratios_soa: np.ndarray,
        alpha: float,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray]:
        arr = np.ascontiguousarray(ratios_soa, dtype=np.float64)
        if arr.ndim != 2:
            raise ValueError("ratios_soa must be 2D of shape (m, batch)")
        m, batch = arr.shape
        out_k = np.empty(batch, dtype=np.int32)
        out_margin = np.empty(batch, dtype=np.float64)
        fn = getattr(self._lib, f"fdrcert_wbh_stepup_batch_{backend}")
        rc = fn(
            arr.ctypes.data_as(_C_DOUBLE_P),
            m,
            batch,
            float(alpha),
            out_k.ctypes.data_as(_C_INT32_P),
            out_margin.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_wbh_stepup_batch_{backend} returned {rc}")
        return out_k, out_margin

    def sl_argmin_batch(
        self,
        p_sorted_soa: np.ndarray,
        alpha: float,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray]:
        arr = np.ascontiguousarray(p_sorted_soa, dtype=np.float64)
        if arr.ndim != 2:
            raise ValueError("p_sorted_soa must be 2D of shape (m, batch)")
        m, batch = arr.shape
        out_r = np.empty(batch, dtype=np.int32)
        out_obj = np.empty(batch, dtype=np.float64)
        fn = getattr(self._lib, f"fdrcert_sl_argmin_batch_{backend}")
        rc = fn(
            arr.ctypes.data_as(_C_DOUBLE_P),
            m,
            batch,
            float(alpha),
            out_r.ctypes.data_as(_C_INT32_P),
            out_obj.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_sl_argmin_batch_{backend} returned {rc}")
        return out_r, out_obj

    def fallback_harmonic_batch(
        self,
        w_soa: np.ndarray,
        d_soa: np.ndarray,
        alpha_vec: np.ndarray,
        c_factors: np.ndarray,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        w_arr = np.ascontiguousarray(w_soa, dtype=np.float64)
        d_arr = np.ascontiguousarray(d_soa, dtype=np.uint8)
        a_arr = np.ascontiguousarray(alpha_vec, dtype=np.float64)
        c_arr = np.ascontiguousarray(c_factors, dtype=np.float64)
        if w_arr.ndim != 2 or d_arr.shape != w_arr.shape:
            raise ValueError("w_soa and d_soa must have matching 2D shape (m, batch)")
        m, batch = w_arr.shape
        if a_arr.shape != (batch,) or c_arr.shape != (m,):
            raise ValueError("alpha_vec must have shape (batch,) and c_factors shape (m,)")
        out_spent = np.empty(batch, dtype=np.float64)
        out_max = np.empty(batch, dtype=np.float64)
        out_harm = np.empty(batch, dtype=np.float64)
        fn = getattr(self._lib, f"fdrcert_fallback_harmonic_batch_{backend}")
        rc = fn(
            w_arr.ctypes.data_as(_C_DOUBLE_P),
            d_arr.ctypes.data_as(_C_UINT8_P),
            a_arr.ctypes.data_as(_C_DOUBLE_P),
            c_arr.ctypes.data_as(_C_DOUBLE_P),
            m,
            batch,
            out_spent.ctypes.data_as(_C_DOUBLE_P),
            out_max.ctypes.data_as(_C_DOUBLE_P),
            out_harm.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_fallback_harmonic_batch_{backend} returned {rc}")
        return out_spent, out_max, out_harm

    def tv_ripr_dot_batch(
        self,
        r_soa: np.ndarray,
        lr_soa: np.ndarray,
        a_vec: np.ndarray,
        b_vec: np.ndarray,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray]:
        r_arr = np.ascontiguousarray(r_soa, dtype=np.float64)
        lr_arr = np.ascontiguousarray(lr_soa, dtype=np.float64)
        a_arr = np.ascontiguousarray(a_vec, dtype=np.float64)
        b_arr = np.ascontiguousarray(b_vec, dtype=np.float64)
        if r_arr.ndim != 2 or lr_arr.shape != r_arr.shape:
            raise ValueError("r_soa and lr_soa must have matching 2D shape (d, batch)")
        d, batch = r_arr.shape
        if a_arr.shape != (batch,) or b_arr.shape != (batch,):
            raise ValueError("a_vec and b_vec must have shape (batch,)")
        out_exp = np.empty(batch, dtype=np.float64)
        out_head = np.empty(batch, dtype=np.float64)
        fn = getattr(self._lib, f"fdrcert_tv_ripr_dot_batch_{backend}")
        rc = fn(
            r_arr.ctypes.data_as(_C_DOUBLE_P),
            lr_arr.ctypes.data_as(_C_DOUBLE_P),
            a_arr.ctypes.data_as(_C_DOUBLE_P),
            b_arr.ctypes.data_as(_C_DOUBLE_P),
            d,
            batch,
            out_exp.ctypes.data_as(_C_DOUBLE_P),
            out_head.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_tv_ripr_dot_batch_{backend} returned {rc}")
        return out_exp, out_head

    def fd6_etd_pareto_batch(
        self,
        probs_soa: np.ndarray,
        tau_etd: float,
        tau_max: float,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        arr = np.ascontiguousarray(probs_soa, dtype=np.float64)
        if arr.ndim != 2:
            raise ValueError("probs_soa must be 2D of shape (k, batch)")
        k, batch = arr.shape
        out_etd = np.empty(batch, dtype=np.float64)
        out_fdr = np.empty(batch, dtype=np.float64)
        out_pmax = np.empty(batch, dtype=np.float64)
        out_gate = np.empty(batch, dtype=np.uint8)
        fn = getattr(self._lib, f"fdrcert_fd6_etd_pareto_batch_{backend}")
        rc = fn(
            arr.ctypes.data_as(_C_DOUBLE_P),
            k,
            batch,
            float(tau_etd),
            float(tau_max),
            out_etd.ctypes.data_as(_C_DOUBLE_P),
            out_fdr.ctypes.data_as(_C_DOUBLE_P),
            out_pmax.ctypes.data_as(_C_DOUBLE_P),
            out_gate.ctypes.data_as(_C_UINT8_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_fd6_etd_pareto_batch_{backend} returned {rc}")
        return out_etd, out_fdr, out_pmax, out_gate

    def fd7_prior_odds_rerank_batch(
        self,
        probs_soa: np.ndarray,
        base_logits_soa: np.ndarray,
        ctx_delta_soa: np.ndarray,
        odds_ratio_vec: np.ndarray,
        max_abs_delta: float,
        *,
        backend: BackendKind = "avx512",
        out_shifted: np.ndarray | None = None,
        out_reranked: np.ndarray | None = None,
    ) -> tuple[np.ndarray, np.ndarray]:
        p_arr = np.ascontiguousarray(probs_soa, dtype=np.float64)
        b_arr = np.ascontiguousarray(base_logits_soa, dtype=np.float64)
        d_arr = np.ascontiguousarray(ctx_delta_soa, dtype=np.float64)
        r_arr = np.ascontiguousarray(odds_ratio_vec, dtype=np.float64)
        if p_arr.ndim != 2 or b_arr.shape != p_arr.shape or d_arr.shape != p_arr.shape:
            raise ValueError(
                "probs_soa, base_logits_soa, ctx_delta_soa must have matching 2D shape (m, batch)"
            )
        m, batch = p_arr.shape
        if r_arr.shape != (batch,):
            raise ValueError("odds_ratio_vec must have shape (batch,)")
        if out_shifted is None:
            out_shifted = np.empty((m, batch), dtype=np.float64)
        elif (
            out_shifted.shape != (m, batch)
            or out_shifted.dtype != np.float64
            or not out_shifted.flags.c_contiguous
        ):
            raise ValueError("out_shifted must be contiguous float64 array of shape (m, batch)")
        if out_reranked is None:
            out_reranked = np.empty((m, batch), dtype=np.float64)
        elif (
            out_reranked.shape != (m, batch)
            or out_reranked.dtype != np.float64
            or not out_reranked.flags.c_contiguous
        ):
            raise ValueError("out_reranked must be contiguous float64 array of shape (m, batch)")
        fn = getattr(self._lib, f"fdrcert_fd7_prior_odds_rerank_batch_{backend}")
        rc = fn(
            p_arr.ctypes.data_as(_C_DOUBLE_P),
            b_arr.ctypes.data_as(_C_DOUBLE_P),
            d_arr.ctypes.data_as(_C_DOUBLE_P),
            r_arr.ctypes.data_as(_C_DOUBLE_P),
            float(max_abs_delta),
            m,
            batch,
            out_shifted.ctypes.data_as(_C_DOUBLE_P),
            out_reranked.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_fd7_prior_odds_rerank_batch_{backend} returned {rc}")
        return out_shifted, out_reranked

    def fd8_bb_stage2_batch(
        self,
        p_sorted_soa: np.ndarray,
        r_sel_vec: np.ndarray,
        m_fam_vec: np.ndarray,
        q: float,
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        p_arr = np.ascontiguousarray(p_sorted_soa, dtype=np.float64)
        r_arr = np.ascontiguousarray(r_sel_vec, dtype=np.int32)
        m_arr = np.ascontiguousarray(m_fam_vec, dtype=np.int32)
        if p_arr.ndim != 2:
            raise ValueError("p_sorted_soa must be 2D of shape (m_g, batch)")
        m_g, batch = p_arr.shape
        if r_arr.shape != (batch,) or m_arr.shape != (batch,):
            raise ValueError("r_sel_vec and m_fam_vec must have shape (batch,)")
        out_q_eff = np.empty(batch, dtype=np.float64)
        out_k_rej = np.empty(batch, dtype=np.int32)
        out_last_t = np.empty(batch, dtype=np.float64)
        fn = getattr(self._lib, f"fdrcert_fd8_bb_stage2_batch_{backend}")
        rc = fn(
            p_arr.ctypes.data_as(_C_DOUBLE_P),
            r_arr.ctypes.data_as(_C_INT32_P),
            m_arr.ctypes.data_as(_C_INT32_P),
            m_g,
            batch,
            float(q),
            out_q_eff.ctypes.data_as(_C_DOUBLE_P),
            out_k_rej.ctypes.data_as(_C_INT32_P),
            out_last_t.ctypes.data_as(_C_DOUBLE_P),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_fd8_bb_stage2_batch_{backend} returned {rc}")
        return out_q_eff, out_k_rej, out_last_t

    def exact_dot_i64(
        self,
        a: np.ndarray | Sequence[int],
        b: np.ndarray | Sequence[int],
        *,
        backend: BackendKind = "avx512",
    ) -> int:
        a_arr = np.ascontiguousarray(a, dtype=np.int64)
        b_arr = np.ascontiguousarray(b, dtype=np.int64)
        if a_arr.ndim != 1 or b_arr.shape != a_arr.shape:
            raise ValueError("a and b must be equal-length 1D int64 arrays")
        out = ctypes.c_int64(0)
        fn = getattr(self._lib, f"fdrcert_exact_dot_i64_{backend}")
        rc = fn(
            a_arr.ctypes.data_as(_C_INT64_P),
            b_arr.ctypes.data_as(_C_INT64_P),
            len(a_arr),
            ctypes.byref(out),
        )
        if rc != 0:
            raise AVX512BridgeError(f"fdrcert_exact_dot_i64_{backend} returned {rc}")
        return int(out.value)

    def exact_dot_q(
        self,
        xs: Sequence[Fraction],
        ys: Sequence[Fraction],
        *,
        backend: BackendKind = "avx512",
    ) -> Fraction:
        """Exact rational inner product cleared to a common int64 denominator and computed in C11."""
        if len(xs) != len(ys):
            raise ValueError("Vector length mismatch in exact_dot_q")
        if not xs:
            return Fraction(0, 1)
        lcm_x = 1
        for x in xs:
            lcm_x = math.lcm(lcm_x, x.denominator)
        lcm_y = 1
        for y in ys:
            lcm_y = math.lcm(lcm_y, y.denominator)
        ax = [int(x.numerator * (lcm_x // x.denominator)) for x in xs]
        ay = [int(y.numerator * (lcm_y // y.denominator)) for y in ys]
        num = self.exact_dot_i64(ax, ay, backend=backend)
        return Fraction(num, lcm_x * lcm_y)

    def exact_sum_q(self, xs: Sequence[Fraction], *, backend: BackendKind = "avx512") -> Fraction:
        """Exact rational sum routed through C11 `exact_dot_i64_{backend}`."""
        ones = [Fraction(1, 1)] * len(xs)
        return self.exact_dot_q(xs, ones, backend=backend)

    def evaluate_golden_vector(
        self,
        pillar: str,
        inputs: dict[str, Any],
        *,
        backend: BackendKind = "avx512",
    ) -> tuple[bool, Fraction]:
        """Evaluate any Lean golden vector using the C11 DLL (`avx512` or `scalar`) for exact parity."""
        payload = parse_pillar_payload(pillar, inputs)
        zero = Fraction(0, 1)
        one = Fraction(1, 1)

        if isinstance(payload, FD1aCert):
            mix = self.exact_dot_q(
                [payload.c, one - payload.c],
                [payload.fw, payload.f0],
                backend=backend,
            )
            ok = (
                zero <= payload.c <= one
                and zero <= payload.fw <= one
                and zero <= payload.f0 <= payload.q0
                and zero < payload.beta < payload.q < one
                and payload.q0 * (one - payload.beta) == payload.q - payload.beta
                and (payload.fw <= payload.q or payload.c <= payload.beta)
            )
            return ok, payload.q - mix

        if isinstance(payload, FD1bCert):
            m_q = Fraction(payload.m, 1)
            k = len(payload.ratios)
            w_sum = self.exact_sum_q(payload.ws, backend=backend)
            r_sum = self.exact_sum_q(payload.ratios, backend=backend)
            ok = (
                payload.m > 0
                and payload.alpha > zero
                and all(w >= zero for w in payload.ws)
                and w_sum == m_q
                and all(m_q * r <= payload.alpha * Fraction(k, 1) for r in payload.ratios)
                and abs(payload.q0 - payload.qr) <= payload.delta
                and payload.qr <= payload.beta
            )
            return ok, payload.alpha * Fraction(k * k, 1) - m_q * r_sum

        if isinstance(payload, FD2aCert):
            m_q = Fraction(payload.m, 1)
            e_sum = self.exact_sum_q(payload.es, backend=backend)
            cdfs = [min(one, e * payload.t) for e in payload.es]
            cdf_sum = self.exact_sum_q(cdfs, backend=backend)
            ok = (
                payload.m > 0
                and zero <= payload.t <= one
                and all(e >= zero for e in payload.es)
                and e_sum <= m_q
            )
            return ok, m_q * payload.t - cdf_sum

        if isinstance(payload, FD2bCert):
            m_q = Fraction(payload.m, 1)
            obj_r = self.exact_dot_q(
                [m_q, -payload.alpha], [payload.pr, Fraction(payload.r, 1)], backend=backend
            )
            obj_j = self.exact_dot_q(
                [m_q, -payload.alpha], [payload.pj, Fraction(payload.j, 1)], backend=backend
            )
            ok = (
                payload.m > 0
                and payload.r < payload.j
                and payload.b >= 1
                and zero < payload.alpha < one
                and zero <= payload.gamma < payload.gamma0 < one
                and obj_r < obj_j
                and Fraction(payload.b, 1) * (one - payload.gamma) * (one - payload.gamma0)
                < payload.gamma0 - payload.gamma
            )
            residual = self.exact_dot_q(
                [m_q, -payload.alpha],
                [payload.pj - payload.pr, Fraction(payload.j - payload.r, 1)],
                backend=backend,
            )
            return ok, residual

        if isinstance(payload, FD3aCert):
            numer = Fraction(payload.r + 1, 1) * payload.alpha
            denom = self.exact_dot_q(
                [Fraction(payload.i, 1), Fraction(payload.m - payload.r, 1)],
                [payload.alpha, one - payload.alpha],
                backend=backend,
            )
            ok = (
                payload.m >= 2
                and 1 <= payload.i < payload.m
                and payload.r + 1 <= payload.i
                and zero < payload.alpha < one
            )
            return ok, denom - numer

        if isinstance(payload, FD3bCert):
            w_sum = self.exact_sum_q(payload.ws, backend=backend)
            ok = (
                payload.alpha >= zero
                and len(payload.ws) == len(payload.ds)
                and all(w >= zero for w in payload.ws)
                and w_sum == one
                and 1 <= payload.i <= payload.m
                and payload.level >= zero
            )
            if len(payload.ws) == len(payload.ds):
                carry = zero
                spent_terms: list[Fraction] = []
                for w, d in zip(payload.ws, payload.ds, strict=True):
                    lvl = payload.alpha * w + carry
                    if d:
                        carry = lvl
                    else:
                        spent_terms.append(lvl)
                        carry = zero
                spent_terms.append(carry)
                spent = self.exact_sum_q(spent_terms, backend=backend)
            else:
                spent = zero
            if 1 <= payload.i <= payload.m:
                _ = one + harmonic_q(payload.m) - harmonic_q(payload.m - payload.i + 1)
            return ok, payload.alpha - spent

        if isinstance(payload, FD4aCert):
            xi = max(payload.b * payload.alpha, payload.alpha * payload.alpha)
            _ = self.exact_dot_q(
                [payload.eps, one - payload.eps], [payload.iTot, payload.iTot], backend=backend
            )
            ok = (
                zero < payload.alpha < one
                and zero < payload.b <= one
                and zero <= payload.eps <= one
                and payload.iTot >= zero
            )
            return ok, payload.alpha - xi

        if isinstance(payload, FD4bCert):
            nu_all = payload.nuPre + payload.nuSuf
            f_all = payload.fPre + payload.fSuf
            sum_pre = self.exact_sum_q(payload.nuPre, backend=backend)
            sum_all = self.exact_sum_q(nu_all, backend=backend)
            ok = (
                len(payload.nuPre) == len(payload.fPre)
                and len(payload.nuSuf) == len(payload.fSuf)
                and all(w >= zero for w in payload.nuPre)
                and all(w >= zero for w in payload.nuSuf)
                and all(f >= zero for f in f_all)
                and is_non_decreasing_q(f_all)
                and sum_all > zero
                and sum_pre <= payload.alpha * sum_all
            )
            if len(payload.nuPre) == len(payload.fPre) and len(payload.nuSuf) == len(payload.fSuf):
                dot_pre = self.exact_dot_q(payload.nuPre, payload.fPre, backend=backend)
                dot_all = self.exact_dot_q(nu_all, f_all, backend=backend)
                residual = sum_pre * dot_all - dot_pre * sum_all
            else:
                residual = zero
            return ok, residual

        if isinstance(payload, FD5aCert):
            n = len(payload.p)
            same_len = (
                len(payload.rU) == n
                and len(payload.es) == n
                and len(payload.dp) == n
                and len(payload.dm) == n
                and len(payload.r) == n
                and len(payload.gp) == n
                and len(payload.gm) == n
            )
            if not same_len:
                return False, zero
            dot_ru_e = self.exact_dot_q(payload.rU, payload.es, backend=backend)
            dot_r_e = self.exact_dot_q(payload.r, payload.es, backend=backend)
            ok = (
                zero < payload.a < one < payload.b
                and zero < payload.eps0 < one
                and zero <= payload.delta <= payload.eps0
                and zip_sub_q(payload.rU, payload.p) == zip_sub_q(payload.dp, payload.dm)
                and zip_sub_q(payload.r, payload.p) == zip_sub_q(payload.gp, payload.gm)
                and all(d * (payload.b - e) == zero for d, e in zip(payload.dp, payload.es, strict=True))
                and all(d * (e - payload.a) == zero for d, e in zip(payload.dm, payload.es, strict=True))
                and all(d >= zero for d in payload.dp)
                and all(d >= zero for d in payload.dm)
                and all(g >= zero for g in payload.gp)
                and all(g >= zero for g in payload.gm)
                and self.exact_sum_q(payload.p, backend=backend) == one
                and self.exact_sum_q(payload.dp, backend=backend) == payload.eps0
                and self.exact_sum_q(payload.dm, backend=backend) == payload.eps0
                and self.exact_sum_q(payload.gp, backend=backend) == payload.delta
                and self.exact_sum_q(payload.gm, backend=backend) == payload.delta
                and dot_ru_e == one
                and all(payload.a <= e <= payload.b for e in payload.es)
            )
            return ok, one - dot_r_e

        if isinstance(payload, FD5bCert):
            _ = self.exact_dot_q(
                [payload.lam, one - payload.lam],
                [payload.e1, payload.e2],
                backend=backend,
            )
            ok = (
                zero <= payload.lam <= one
                and payload.e1 <= one
                and payload.e2 <= one
                and payload.m0 >= zero
                and all(zero <= e <= one for e in payload.es)
            )
            acc = payload.m0
            for e in payload.es:
                acc = self.exact_dot_q([acc], [e], backend=backend)
            return ok, payload.m0 - acc

        if isinstance(payload, FD6aCert):
            etd = self.exact_sum_q(payload.ps[: payload.k], backend=backend)
            ok = payload.k > 0 and all(zero <= p <= one for p in payload.ps)
            return ok, Fraction(payload.k, 1) - etd

        if isinstance(payload, FD6bCert):
            top_k = payload.ps[: payload.k]
            etd = self.exact_sum_q(top_k, backend=backend)
            p_max = max_list_q(top_k)
            gate = (etd >= payload.tauEtd) or (p_max >= payload.tauMax)
            ok = (
                payload.k > 0
                and zero < payload.tauMax <= payload.tauEtd <= Fraction(payload.k, 1)
                and all(zero <= p <= one for p in payload.ps)
                and gate == payload.expectedRetain
            )
            return ok, max(etd - payload.tauEtd, p_max - payload.tauMax)

        if isinstance(payload, FD7aCert):
            den1 = self.exact_dot_q([payload.p1, one - payload.p1], [payload.r, one], backend=backend)
            den2 = self.exact_dot_q([payload.p2, one - payload.p2], [payload.r, one], backend=backend)
            residual = self.exact_dot_q(
                [payload.p2 * payload.r, -(payload.p1 * payload.r)],
                [den1, den2],
                backend=backend,
            )
            ok = (
                zero <= payload.p1 <= one
                and zero <= payload.p2 <= one
                and payload.p1 < payload.p2
                and payload.r > zero
                and payload.kSrc > 1
                and 1 <= payload.kTgt <= payload.kSrc
                and 1 <= payload.rank <= payload.kSrc
            )
            return ok, residual

        if isinstance(payload, FD7bCert):
            ok = (
                payload.bound >= zero
                and abs(payload.d1) <= payload.bound
                and abs(payload.d2) <= payload.bound
            )
            margin_shift = self.exact_dot_q([one, -one], [payload.d1, payload.d2], backend=backend)
            residual = Fraction(2, 1) * payload.bound - abs(margin_shift)
            return ok, residual

        if isinstance(payload, FD8aCert):
            ok = zero < payload.q < one and 1 <= payload.rSel <= payload.mFam
            residual = self.exact_dot_q(
                [payload.q, -payload.q],
                [Fraction(payload.mFam, 1), Fraction(payload.rSel, 1)],
                backend=backend,
            )
            return ok, residual

        if isinstance(payload, FD8bCert):
            m_q = Fraction(payload.mFam, 1)
            q_r = self.exact_dot_q([payload.q], [Fraction(payload.rSel, 1)], backend=backend)
            err_sum = self.exact_sum_q(payload.famErrs, backend=backend)
            ok = (
                zero < payload.q < one
                and 1 <= payload.rSel <= payload.mFam
                and len(payload.famErrs) <= payload.rSel
                and all(zero <= f and f * m_q <= q_r for f in payload.famErrs)
            )
            return ok, q_r - err_sum

        raise AVX512BridgeError(f"Unsupported payload type: {type(payload).__name__}")


def assert_bit_identical_f64(a: np.ndarray, b: np.ndarray, label: str = "array") -> None:
    """Assert strict 0.0-ULP raw IEEE-754 uint64 bit-identity between two float64 arrays."""
    a64 = np.ascontiguousarray(a, dtype=np.float64).view(np.uint64)
    b64 = np.ascontiguousarray(b, dtype=np.float64).view(np.uint64)
    if a64.shape != b64.shape or not np.array_equal(a64, b64):
        diff_idx = np.flatnonzero(a64 != b64)
        first = int(diff_idx[0]) if len(diff_idx) > 0 else -1
        raise AssertionError(
            f"0.0-ULP bit-identity violation in {label}: {len(diff_idx)} mismatches (first idx={first})"
        )
