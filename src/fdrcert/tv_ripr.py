"""FD5 (arXiv:2611.02130): TV-Ball Composite-Null RIPr & Supermartingale Verifier + Exact Solver.

Exact zero-float rational verification and closed-form O(d log d) exact rational KKT solver for:
  - FD5a: TV-ball Reverse Information Projection (RIPr) KKT complementarity, normalization,
          TV distance D_TV(R_U, P) = eps0, and sup_{R in B_TV(P, eps0)} E_R[E_U] <= 1 (Thm. 2.2)
  - FD5b: Composite-null e-variable convexity & non-negative test supermartingale chain (Thm. 2.5)
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from fdrcert.ir import FD5aCert, FD5bCert
from fdrcert.rat_q import dot_q, format_rat_q, sum_q, tv_l1_q, zip_sub_q
from fdrcert.receipts import (
    CODE_FD5_TV_RIPR_KKT_FAIL,
    FDRCertError,
    FDRCertReceipt,
    build_receipt,
)


def martingale_chain_exact(m0: Fraction, es: Sequence[Fraction]) -> Fraction:
    """Exact product M_n = M_0 * prod_t E_t."""
    acc = m0
    for e in es:
        acc *= e
    return acc


def solve_tv_ripr_exact(
    p: Sequence[Fraction],
    u: Sequence[Fraction],
    eps0: Fraction,
    *,
    test_r: Sequence[Fraction] | None = None,
) -> FD5aCert:
    """Exact O(d log d) zero-float rational solver for TV-ball RIPr (Eqs. 10-11, Thm. 2.2).

    Given exact simplex distributions P (strictly positive) and U with 0 < eps0 < D_TV(U, P),
    solves the exact piecewise-linear KKT equations:
      sum_i (a * P_i - U_i)_+ = a * eps0,   0 < a < 1
      sum_i (U_i - b * P_i)_+ = b * eps0,   b > 1
    and constructs a full certified `FD5aCert` passing `verify_fd5a`.
    """
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    d = len(p)
    if d < 2 or len(u) != d:
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "P and U must be equal-length distributions (d >= 2).")
    if any(pi <= zero for pi in p) or any(ui < zero for ui in u):
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "P must be strictly positive and U non-negative.")
    if sum_q(p) != one or sum_q(u) != one:
        raise FDRCertError(
            CODE_FD5_TV_RIPR_KKT_FAIL,
            f"P and U must sum to 1, got sum(P)={sum_q(p)}, sum(U)={sum_q(u)}",
        )
    tv_up = tv_l1_q(u, p) / Fraction(2, 1)
    if not (zero < eps0 < tv_up and eps0 < one):
        raise FDRCertError(
            CODE_FD5_TV_RIPR_KKT_FAIL,
            f"TV radius eps0={eps0} must lie in (0, min(1, D_TV(U, P)={tv_up}))",
        )

    ratios = [ui / pi for pi, ui in zip(p, u, strict=True)]
    order_asc = sorted(range(d), key=lambda k: ratios[k])

    # Solve Eq. 10 for exact a in (0, 1): sum_{r_i <= a} (a*P_i - U_i) = a * eps0
    a_sol: Fraction | None = None
    cum_p = zero
    cum_u = zero
    for pos, idx in enumerate(order_asc):
        cum_p += p[idx]
        cum_u += u[idx]
        if cum_p <= eps0:
            continue
        cand_a = cum_u / (cum_p - eps0)
        lo_knot = ratios[idx]
        hi_knot = ratios[order_asc[pos + 1]] if pos + 1 < d else one
        if lo_knot <= cand_a <= hi_knot and zero < cand_a < one:
            a_sol = cand_a
            break
    if a_sol is None:
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "Failed to bracket exact lower RIPr threshold a.")

    # Solve Eq. 11 for exact b > 1: sum_{r_i >= b} (U_i - b*P_i) = b * eps0
    b_sol: Fraction | None = None
    order_desc = list(reversed(order_asc))
    cum_p = zero
    cum_u = zero
    for pos, idx in enumerate(order_desc):
        cum_p += p[idx]
        cum_u += u[idx]
        cand_b = cum_u / (cum_p + eps0)
        hi_knot = ratios[idx]
        lo_knot = ratios[order_desc[pos + 1]] if pos + 1 < d else one
        if lo_knot <= cand_b <= hi_knot and cand_b > one:
            b_sol = cand_b
            break
    if b_sol is None:
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "Failed to bracket exact upper RIPr threshold b.")

    es: list[Fraction] = []
    r_u: list[Fraction] = []
    dp: list[Fraction] = []
    dm: list[Fraction] = []
    for pi, ui, ri in zip(p, u, ratios, strict=True):
        if ri > b_sol:
            ei = b_sol
            rui = ui / b_sol
            dp.append(rui - pi)
            dm.append(zero)
        elif ri < a_sol:
            ei = a_sol
            rui = ui / a_sol
            dp.append(zero)
            dm.append(pi - rui)
        else:
            ei = ri
            rui = pi
            dp.append(zero)
            dm.append(zero)
        es.append(ei)
        r_u.append(rui)

    r_vec = tuple(test_r) if test_r is not None else tuple(r_u)
    if len(r_vec) != d:
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "test_r length mismatch.")
    gp = tuple(max(ri - pi, zero) for ri, pi in zip(r_vec, p, strict=True))
    gm = tuple(max(pi - ri, zero) for ri, pi in zip(r_vec, p, strict=True))
    delta = sum_q(gp)

    cert = FD5aCert(
        a=a_sol,
        b=b_sol,
        eps0=eps0,
        delta=delta,
        rU=tuple(r_u),
        p=tuple(p),
        r=r_vec,
        dp=tuple(dp),
        dm=tuple(dm),
        gp=gp,
        gm=gm,
        es=tuple(es),
    )
    ok, _ = verify_fd5a(cert)
    if not ok:
        raise FDRCertError(CODE_FD5_TV_RIPR_KKT_FAIL, "Constructed RIPr candidate failed exact KKT audit.")
    return cert


def verify_fd5a(cert: FD5aCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD5aCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    n = len(cert.p)
    same_len = (
        len(cert.rU) == n
        and len(cert.es) == n
        and len(cert.dp) == n
        and len(cert.dm) == n
        and len(cert.r) == n
        and len(cert.gp) == n
        and len(cert.gm) == n
    )
    if not same_len:
        return False, zero
    ok = (
        zero < cert.a < one < cert.b
        and zero < cert.eps0 < one
        and zero <= cert.delta <= cert.eps0
        and zip_sub_q(cert.rU, cert.p) == zip_sub_q(cert.dp, cert.dm)
        and zip_sub_q(cert.r, cert.p) == zip_sub_q(cert.gp, cert.gm)
        and all(d * (cert.b - e) == zero for d, e in zip(cert.dp, cert.es, strict=True))
        and all(d * (e - cert.a) == zero for d, e in zip(cert.dm, cert.es, strict=True))
        and all(d >= zero for d in cert.dp)
        and all(d >= zero for d in cert.dm)
        and all(g >= zero for g in cert.gp)
        and all(g >= zero for g in cert.gm)
        and sum_q(cert.p) == one
        and sum_q(cert.dp) == cert.eps0
        and sum_q(cert.dm) == cert.eps0
        and sum_q(cert.gp) == cert.delta
        and sum_q(cert.gm) == cert.delta
        and dot_q(cert.rU, cert.es) == one
        and all(cert.a <= e <= cert.b for e in cert.es)
    )
    residual = one - dot_q(cert.r, cert.es)
    return ok, residual


def certify_fd5a(cert: FD5aCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD5aCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd5a(cert)
    code = None if ok else CODE_FD5_TV_RIPR_KKT_FAIL
    details: dict[str, str | int] = {"dim": len(cert.p)}
    if len(cert.rU) == len(cert.p):
        details["sum_rU"] = format_rat_q(sum_q(cert.rU))
        details["tv_l1_rU_p"] = format_rat_q(tv_l1_q(cert.rU, cert.p))
    if len(cert.r) == len(cert.es):
        details["expected_e_under_r"] = format_rat_q(dot_q(cert.r, cert.es))
    receipt = build_receipt(
        pillar="FD5a",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details=details,
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD5_TV_RIPR_KKT_FAIL,
            f"FD5a TV-ball RIPr KKT check failed: residual={format_rat_q(residual)}",
        )
    return receipt


def verify_fd5b(cert: FD5bCert) -> tuple[bool, Fraction]:
    """Exact Lean-mirrored checker for FD5bCert returning (verdict, residual)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    ok = (
        zero <= cert.lam <= one
        and cert.e1 <= one
        and cert.e2 <= one
        and cert.m0 >= zero
        and all(zero <= e <= one for e in cert.es)
    )
    residual = cert.m0 - martingale_chain_exact(cert.m0, cert.es)
    return ok, residual


def certify_fd5b(cert: FD5bCert, *, fail_closed: bool = False) -> FDRCertReceipt:
    """Verify FD5bCert and emit a tamper-evident receipt."""
    ok, residual = verify_fd5b(cert)
    code = None if ok else CODE_FD5_TV_RIPR_KKT_FAIL
    receipt = build_receipt(
        pillar="FD5b",
        verdict=ok,
        residual=residual,
        canonical_payload=cert.to_canonical_dict(),
        error_code=code,
        details={
            "mixture_e": format_rat_q(cert.lam * cert.e1 + (Fraction(1, 1) - cert.lam) * cert.e2),
            "terminal_martingale": format_rat_q(martingale_chain_exact(cert.m0, cert.es)),
        },
    )
    if fail_closed and not ok:
        raise FDRCertError(
            CODE_FD5_TV_RIPR_KKT_FAIL,
            f"FD5b convex mixture or supermartingale chain failed: residual={format_rat_q(residual)}",
        )
    return receipt
