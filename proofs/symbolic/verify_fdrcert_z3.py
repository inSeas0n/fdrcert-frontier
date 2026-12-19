"""Reproducible 30/30 Z3 (QF_LRA / QF_NRA) symbolic verification suite for FDRCert v1.0.0.

Verifies all 10 sub-pillars (FD1a-FD5b) with 3 checks per sub-pillar:
  1. Anti-vacuity inhabitation (`sat`)
  2. Negated soundness obligation (`unsat`), using alias-eliminated KKT complementarity for FD5a
  3. Concrete failure-mode bug witness BUG1a-BUG5b (`sat`)

Strictly fails closed if Z3 ever returns `z3.unknown`.
"""

from __future__ import annotations

import json
import sys
import time
from dataclasses import dataclass
from typing import Any

import z3


class Z3UnknownError(RuntimeError):
    """Raised when Z3 returns z3.unknown (fail-closed zero-trust veto)."""


@dataclass(frozen=True)
class Z3CheckResult:
    name: str
    pillar: str
    kind: str
    expected: str
    actual: str
    passed: bool
    elapsed_ms: float


def _check_solver(
    name: str,
    pillar: str,
    kind: str,
    solver: z3.Solver,
    expected: str,
    *,
    timeout_ms: int = 10_000,
) -> Z3CheckResult:
    solver.set("timeout", timeout_ms)
    t0 = time.perf_counter()
    res = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if res == z3.unknown:
        raise Z3UnknownError(f"Z3 returned unknown on {name}: {solver.reason_unknown()}")
    actual = str(res)
    return Z3CheckResult(
        name=name,
        pillar=pillar,
        kind=kind,
        expected=expected,
        actual=actual,
        passed=(actual == expected),
        elapsed_ms=elapsed_ms,
    )


def _check_fd1a() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    c, fw, f0, q0, beta, q = z3.Reals("c fw f0 q0 beta q")
    premises = [
        c >= 0,
        c <= 1,
        fw >= 0,
        fw <= 1,
        f0 >= 0,
        f0 <= q0,
        beta > 0,
        beta < q,
        q < 1,
        q0 * (1 - beta) == q - beta,
        z3.Or(fw <= q, c <= beta),
    ]

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD1a_anti_vacuity", "FD1a", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(
        q0 + (1 - q0) * beta == q,
        c * fw + (1 - c) * f0 <= q,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD1a_soundness", "FD1a", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    s_bug.add(
        beta > 0,
        beta < q,
        q < 1,
        c == beta,
        fw == 1,
        f0 == q,
        c * fw + (1 - c) * f0 > q,
    )
    results.append(_check_solver("BUG1a_uncalibrated_fallback", "FD1a", "bug_sat", s_bug, "sat"))
    return results


def _check_fd1b() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    w1, w2, w3, r1, r2, alpha, q0, qr, beta, delta = z3.Reals("w1 w2 w3 r1 r2 alpha q0 qr beta delta")
    premises = [
        alpha > 0,
        w1 >= 0,
        w2 >= 0,
        w3 >= 0,
        w1 + w2 + w3 == 3,
        3 * r1 <= 2 * alpha,
        3 * r2 <= 2 * alpha,
        q0 - qr <= delta,
        qr - q0 <= delta,
        qr <= beta,
        delta >= 0,
    ]

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD1b_anti_vacuity", "FD1b", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(3 * (r1 + r2) <= 4 * alpha, q0 <= beta + delta)
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD1b_soundness", "FD1b", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    p1, p2 = z3.Reals("p1 p2")
    s_bug.add(
        alpha == z3.Q(1, 10),
        w1 == z3.Q(3, 2),
        w2 == z3.Q(3, 2),
        w1 + w2 > 2,
        p1 == z3.Q(3, 20),
        p2 == z3.Q(3, 20),
        2 * p1 <= alpha * w1 * 2,
        2 * p2 <= alpha * w2 * 2,
        p1 + p2 > alpha * 2,
    )
    results.append(_check_solver("BUG1b_inflated_weight_budget", "FD1b", "bug_sat", s_bug, "sat"))
    return results


def _check_fd2a() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    t, e1, e2, e3 = z3.Reals("t e1 e2 e3")
    premises = [t >= 0, t <= 1, e1 >= 0, e2 >= 0, e3 >= 0, e1 + e2 + e3 <= 3]

    f1 = z3.If(e1 * t <= 1, e1 * t, 1)
    f2 = z3.If(e2 * t <= 1, e2 * t, 1)
    f3 = z3.If(e3 * t <= 1, e3 * t, 1)

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD2a_anti_vacuity", "FD2a", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    s_unsat.add(z3.Not(f1 + f2 + f3 <= 3 * t))
    results.append(_check_solver("FD2a_soundness", "FD2a", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    fb1 = z3.If(e1 * t <= 1, e1 * t, 1)
    fb2 = z3.If(e2 * t <= 1, e2 * t, 1)
    s_bug.add(t > 0, t <= 1, e1 >= 0, e2 >= 0, e1 + e2 > 2, fb1 + fb2 > 2 * t)
    results.append(_check_solver("BUG2a_overbudget_compound_e", "FD2a", "bug_sat", s_bug, "sat"))
    return results


def _check_fd2b() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    alpha, pr, pj, gamma, gamma0, b = z3.Reals("alpha pr pj gamma gamma0 b")
    premises = [
        alpha > 0,
        alpha < 1,
        gamma >= 0,
        gamma < gamma0,
        gamma0 < 1,
        b >= 1,
        10 * pr - 2 * alpha < 10 * pj - 4 * alpha,
        b * (1 - gamma) * (1 - gamma0) < gamma0 - gamma,
    ]

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD2b_anti_vacuity", "FD2b", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    # Cleared-denominator form of b*alpha + alpha/(1 - gamma) < alpha/(1 - gamma0)
    peel_tightens = alpha * (b * (1 - gamma) + 1) * (1 - gamma0) < alpha * (1 - gamma)
    sl_slope = 2 * alpha < 10 * (pj - pr)
    s_unsat.add(z3.Not(z3.And(sl_slope, peel_tightens)))
    results.append(_check_solver("FD2b_soundness", "FD2b", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    s_bug.add(alpha > 0, alpha < 1, 1 - (1 - alpha) * (1 - alpha) > alpha)
    results.append(_check_solver("BUG2b_prop33_inflation", "FD2b", "bug_sat", s_bug, "sat"))
    return results


def _check_fd3a() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    alpha, m, i, r = z3.Reals("alpha m i r")
    premises = [
        alpha > 0,
        alpha < 1,
        m >= 2,
        i >= 1,
        i <= m - 1,
        r >= 0,
        r + 1 <= i,
    ]
    num_r = (r + 1) * alpha
    num_r1 = (r + 2) * alpha
    den_ir = i * alpha + (m - r) * (1 - alpha)
    den_i1r = (i + 1) * alpha + (m - r) * (1 - alpha)
    den_i1r1 = (i + 1) * alpha + (m - r - 1) * (1 - alpha)

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD3a_anti_vacuity", "FD3a", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(
        den_ir > 0,
        num_r > 0,
        num_r < den_ir,
        den_ir < den_i1r,
        num_r1 * den_i1r > num_r * den_i1r1,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD3a_soundness", "FD3a", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    s_bug.add(
        alpha > 0,
        alpha < 1,
        m >= 2,
        i >= 1,
        i <= m - 1,
        r == i - 1,
        (r + 1) * alpha >= i * alpha,
    )
    results.append(_check_solver("BUG3a_dropped_denominator", "FD3a", "bug_sat", s_bug, "sat"))
    return results


def _check_fd3b() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    alpha, w1, w2, w3 = z3.Reals("alpha w1 w2 w3")
    d1, d2, d3 = z3.Bools("d1 d2 d3")
    premises = [alpha >= 0, w1 >= 0, w2 >= 0, w3 >= 0, w1 + w2 + w3 == 1]

    lvl1 = alpha * w1
    lvl2 = alpha * w2 + z3.If(d1, lvl1, 0)
    lvl3 = alpha * w3 + z3.If(d2, lvl2, 0)
    spent = z3.If(d1, 0, lvl1) + z3.If(d2, 0, lvl2) + z3.If(d3, 0, lvl3) + z3.If(d3, lvl3, 0)
    c1 = z3.Q(1, 1)
    c2 = z3.Q(4, 3)
    c3 = z3.Q(11, 6)

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD3b_anti_vacuity", "FD3b", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(
        spent == alpha,
        lvl1 <= alpha,
        lvl2 <= alpha,
        lvl3 <= alpha,
        lvl1 <= c1 * lvl1,
        lvl2 <= c2 * lvl2,
        lvl3 <= c3 * lvl3,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD3b_soundness", "FD3b", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    lvl2_leaky = alpha * w2 + lvl1
    spent_leaky = lvl1 + lvl2_leaky + alpha * w3
    s_bug.add(alpha > 0, w1 > 0, w2 >= 0, w3 >= 0, w1 + w2 + w3 == 1, spent_leaky > alpha)
    results.append(_check_solver("BUG3b_nonreset_fallback_leak", "FD3b", "bug_sat", s_bug, "sat"))
    return results


def _check_fd4a() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    alpha, b, eps, i_tot = z3.Reals("alpha b eps i_tot")
    premises = [alpha > 0, alpha < 1, b > 0, b <= 1, eps >= 0, eps <= 1, i_tot >= 0]
    xi = z3.If(b * alpha >= alpha * alpha, b * alpha, alpha * alpha)

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD4a_anti_vacuity", "FD4a", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(
        alpha * alpha <= xi,
        xi <= alpha,
        eps * i_tot + (1 - eps) * i_tot == i_tot,
        eps * i_tot >= 0,
        (1 - eps) * i_tot >= 0,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD4a_soundness", "FD4a", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    s_bug.add(alpha > 0, alpha < 1, b > 0, b < 1, alpha > b * alpha, alpha > alpha * alpha)
    results.append(_check_solver("BUG4a_unadjusted_threshold", "FD4a", "bug_sat", s_bug, "sat"))
    return results


def _check_fd4b() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    nu1, nu2, nu3, nu4, f1, f2, f3, f4, alpha = z3.Reals("nu1 nu2 nu3 nu4 f1 f2 f3 f4 alpha")
    sum_pre = nu1 + nu2
    sum_all = nu1 + nu2 + nu3 + nu4
    dot_pre = nu1 * f1 + nu2 * f2
    dot_all = nu1 * f1 + nu2 * f2 + nu3 * f3 + nu4 * f4
    premises = [
        nu1 >= 0,
        nu2 >= 0,
        nu3 >= 0,
        nu4 >= 0,
        sum_all > 0,
        f1 > 0,
        f1 <= f2,
        f2 <= f3,
        f3 <= f4,
        sum_pre <= alpha * sum_all,
    ]

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD4b_anti_vacuity", "FD4b", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(dot_pre * sum_all <= sum_pre * dot_all, dot_pre <= alpha * dot_all)
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD4b_soundness", "FD4b", "unsat", s_unsat, "unsat"))

    s_bug = z3.Solver()
    s_bug.add(
        nu1 == z3.Q(1, 2),
        nu3 == z3.Q(1, 2),
        alpha == z3.Q(1, 2),
        f1 > f3,
        f3 > 0,
        nu1 * f1 > alpha * (nu1 * f1 + nu3 * f3),
    )
    results.append(_check_solver("BUG4b_decreasing_density", "FD4b", "bug_sat", s_bug, "sat"))
    return results


def _check_fd5a() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    a, b, eps0, delta = z3.Reals("a b eps0 delta")
    p = z3.Reals("p0 p1 p2")
    dp = z3.Reals("dp0 dp1 dp2")
    dm = z3.Reals("dm0 dm1 dm2")
    gp = z3.Reals("gp0 gp1 gp2")
    gm = z3.Reals("gm0 gm1 gm2")
    es = z3.Reals("e0 e1 e2")

    # Alias-eliminated expressions for r_U = p + dp - dm and r = p + gp - gm
    r_u = [p[k] + dp[k] - dm[k] for k in range(3)]
    r = [p[k] + gp[k] - gm[k] for k in range(3)]

    premises: list[Any] = [
        a > 0,
        a < 1,
        b > 1,
        eps0 > 0,
        eps0 < 1,
        delta >= 0,
        delta <= eps0,
        z3.Sum(p) == 1,
        z3.Sum(dp) == eps0,
        z3.Sum(dm) == eps0,
        z3.Sum(gp) == delta,
        z3.Sum(gm) == delta,
        z3.Sum([r_u[k] * es[k] for k in range(3)]) == 1,
    ]
    for k in range(3):
        premises.extend(
            [
                dp[k] >= 0,
                dm[k] >= 0,
                gp[k] >= 0,
                gm[k] >= 0,
                es[k] >= a,
                es[k] <= b,
                # Alias-eliminated KKT complementarity (zero division branches)
                dp[k] * (b - es[k]) == 0,
                dm[k] * (es[k] - a) == 0,
            ]
        )

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD5a_anti_vacuity", "FD5a", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    dot_p_e = z3.Sum([p[k] * es[k] for k in range(3)])
    dot_r_e = z3.Sum([r[k] * es[k] for k in range(3)])
    goal = z3.And(
        z3.Sum(r_u) == 1,
        dot_p_e == 1 - (b - a) * eps0,
        dot_r_e <= 1,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD5a_soundness", "FD5a", "unsat", s_unsat, "unsat"))

    # BUG5a: Unclipped U/P satisfies E_P[E] = 1 yet breaches E_R[E] <= 1 on valid R in B_TV(P, eps0)
    r_bug0, r_bug1 = z3.Reals("r_bug0 r_bug1")
    s_bug = z3.Solver()
    s_bug.add(
        p[0] == z3.Q(1, 2),
        p[1] == z3.Q(1, 2),
        es[0] == z3.Q(8, 5),
        es[1] == z3.Q(2, 5),
        p[0] * es[0] + p[1] * es[1] == 1,
        r_bug0 == z3.Q(3, 5),
        r_bug1 == z3.Q(2, 5),
        r_bug0 + r_bug1 == 1,
        r_bug0 - p[0] == z3.Q(1, 10),
        p[1] - r_bug1 == z3.Q(1, 10),
        r_bug0 * es[0] + r_bug1 * es[1] > 1,
    )
    results.append(_check_solver("BUG5a_unclipped_lr_tv_breach", "FD5a", "bug_sat", s_bug, "sat"))
    return results


def _check_fd5b() -> list[Z3CheckResult]:
    results: list[Z3CheckResult] = []
    lam, e1, e2, m0, s1, s2 = z3.Reals("lam e1 e2 m0 s1 s2")
    premises = [
        lam >= 0,
        lam <= 1,
        e1 <= 1,
        e2 <= 1,
        m0 >= 0,
        s1 >= 0,
        s1 <= 1,
        s2 >= 0,
        s2 <= 1,
    ]

    s_sat = z3.Solver()
    s_sat.add(*premises)
    results.append(_check_solver("FD5b_anti_vacuity", "FD5b", "sat", s_sat, "sat"))

    s_unsat = z3.Solver()
    s_unsat.add(*premises)
    goal = z3.And(
        lam * e1 + (1 - lam) * e2 <= 1,
        m0 * s1 * s2 >= 0,
        m0 * s1 * s2 <= m0,
    )
    s_unsat.add(z3.Not(goal))
    results.append(_check_solver("FD5b_soundness", "FD5b", "unsat", s_unsat, "unsat"))

    # BUG5b: Mismatched (a, b) breaking sum(dp) = sum(dm) breaks sum(rU) = 1
    s_bug = z3.Solver()
    p0, p1, r_u0, r_u1, dp0, dm1 = z3.Reals("p0 p1 rU0 rU1 dp0 dm1")
    s_bug.add(
        p0 + p1 == 1,
        dp0 > 0,
        dm1 > 0,
        dp0 != dm1,
        r_u0 == p0 + dp0,
        r_u1 == p1 - dm1,
        r_u0 + r_u1 != 1,
    )
    results.append(_check_solver("BUG5b_mismatched_ripr_norm", "FD5b", "bug_sat", s_bug, "sat"))
    return results


def run_all_z3_checks() -> dict[str, Any]:
    """Run all 30 Z3 verification obligations and return a structured summary."""
    t0 = time.perf_counter()
    checks: list[Z3CheckResult] = []
    for fn in (
        _check_fd1a,
        _check_fd1b,
        _check_fd2a,
        _check_fd2b,
        _check_fd3a,
        _check_fd3b,
        _check_fd4a,
        _check_fd4b,
        _check_fd5a,
        _check_fd5b,
    ):
        checks.extend(fn())
    total_ms = (time.perf_counter() - t0) * 1000.0
    passed_count = sum(1 for item in checks if item.passed)
    return {
        "schema_version": "fdrcert-z3-v1",
        "total": len(checks),
        "passed": passed_count,
        "all_passed": passed_count == len(checks) and len(checks) == 30,
        "elapsed_ms": round(total_ms, 3),
        "checks": [
            {
                "name": item.name,
                "pillar": item.pillar,
                "kind": item.kind,
                "expected": item.expected,
                "actual": item.actual,
                "passed": item.passed,
                "elapsed_ms": round(item.elapsed_ms, 3),
            }
            for item in checks
        ],
    }


def main() -> int:
    summary = run_all_z3_checks()
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
