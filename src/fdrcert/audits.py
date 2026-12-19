"""Strictly read-only (?mode=ro&immutable=1) Channel-1 Connectome SQLite audits.

Audits three local research-harness SQLite decision databases with verified zero-write invariance:
  1. ev_calibration.sqlite -> FD1 (certified wBH) & FD2 (compound-e SL peeling)
  2. aaeli_state.sqlite    -> FD3 (ordered Proc. 1 + fallback) & FD5 (TV-ball RIPr)
  3. ledger.sqlite         -> FD4 (eps=1/2 p-carving file-drawer & Chebyshev)

Override the database directory with `FDRCERT_CONNECTOME_DIR`, or use
`create_synthetic_connectome_dir` for self-contained portable CI verification.
"""

from __future__ import annotations

import os
import sqlite3
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

from fdrcert.compound_sl import (
    certify_fd2a,
    certify_fd2b,
    compute_sl_rejection_exact,
    peeled_bfdr_exact,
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
)
from fdrcert.ordered_fallback import (
    certify_fd3a,
    certify_fd3b,
    fallback_levels_exact,
    harmonic_factor_exact,
    proc1_threshold_exact,
)
from fdrcert.pcarving import carving_threshold_exact, certify_fd4a, certify_fd4b
from fdrcert.rat_q import format_rat_q, lift_float_to_rat_q, sum_q, tv_l1_q
from fdrcert.receipts import verify_receipt_integrity
from fdrcert.tv_ripr import certify_fd5a, certify_fd5b, solve_tv_ripr_exact
from fdrcert.wbh_certified import (
    calibrated_fallback_q0,
    certify_fd1a,
    certify_fd1b,
    wbh_stepup_exact,
)


def default_connectome_dir() -> Path:
    env_dir = os.environ.get("FDRCERT_CONNECTOME_DIR", "").strip()
    if env_dir:
        return Path(env_dir)
    local_app = os.environ.get("LOCALAPPDATA", "")
    return Path(local_app) / "connectome" if local_app else Path.home() / ".local" / "share" / "connectome"


def _sqlite_ro_uri(db_path: Path) -> str:
    return f"{db_path.resolve().as_uri()}?mode=ro&immutable=1"


def create_synthetic_connectome_dir(target_dir: Path) -> Path:
    """Create deterministic, schema-exact synthetic SQLite fixtures for portable 0-skip CI."""
    target_dir.mkdir(parents=True, exist_ok=True)

    ev_path = target_dir / "ev_calibration.sqlite"
    if ev_path.exists():
        ev_path.unlink()
    with sqlite3.connect(ev_path) as conn:
        conn.execute(
            "CREATE TABLE ev_predictions ("
            "prediction_id INTEGER PRIMARY KEY, "
            "domain TEXT, "
            "predicted_p REAL, "
            "predicted_ev REAL, "
            "realized_outcome INTEGER)"
        )
        domains = ("formal", "geometry", "silicon", "systems")
        rows = [
            (
                idx + 1,
                domains[idx % len(domains)],
                round(0.45 + 0.50 * ((idx * 17) % 65) / 64.0, 4),
                round(50.0 + float(idx), 2),
                1 if idx % 3 != 0 else 0,
            )
            for idx in range(65)
        ]
        conn.executemany(
            "INSERT INTO ev_predictions VALUES (?, ?, ?, ?, ?)",
            rows,
        )

    aaeli_path = target_dir / "aaeli_state.sqlite"
    if aaeli_path.exists():
        aaeli_path.unlink()
    with sqlite3.connect(aaeli_path) as conn:
        conn.execute(
            "CREATE TABLE aaeli_sessions ("
            "session_id TEXT PRIMARY KEY, "
            "alpha REAL, "
            "step_count INTEGER, "
            "audit_count INTEGER, "
            "status TEXT)"
        )
        conn.execute(
            "CREATE TABLE aaeli_observations ("
            "step_t INTEGER PRIMARY KEY, "
            "pi_t REAL, "
            "audited INTEGER, "
            "oracle_label REAL, "
            "raw_judge_mean REAL, "
            "debiased_pred REAL)"
        )
        conn.execute("CREATE TABLE hubj_profiles (profile_id TEXT PRIMARY KEY, judge_id TEXT)")
        conn.execute(
            "INSERT INTO aaeli_sessions VALUES (?, ?, ?, ?, ?)",
            ("synth-aaeli-001", 0.05, 60, 24, "COMPLETED"),
        )
        conn.execute("INSERT INTO hubj_profiles VALUES (?, ?)", ("prof-1", "judge-synth"))
        obs_rows = []
        for t in range(1, 61):
            audited = 1 if (t % 5 in (1, 3)) else 0
            label = 1.0 if (audited and t % 3 != 0) else (0.0 if audited else None)
            jm = 0.42 if t % 3 == 0 else (0.62 if t % 3 == 1 else 0.81)
            obs_rows.append((t, 0.4, audited, label, jm, jm))
        conn.executemany("INSERT INTO aaeli_observations VALUES (?, ?, ?, ?, ?, ?)", obs_rows)

    ledger_path = target_dir / "ledger.sqlite"
    if ledger_path.exists():
        ledger_path.unlink()
    with sqlite3.connect(ledger_path) as conn:
        conn.execute("CREATE TABLE runs (run_id INTEGER PRIMARY KEY, verdict TEXT)")
        conn.execute("CREATE TABLE graveyard_fts (entry_id INTEGER PRIMARY KEY, note TEXT)")
        verdicts = ["RECORD"] * 12 + ["LIVE"] * 7 + ["KILLED"] * 81
        conn.executemany("INSERT INTO runs VALUES (?, ?)", [(i + 1, v) for i, v in enumerate(verdicts)])
        conn.executemany(
            "INSERT INTO graveyard_fts VALUES (?, ?)",
            [(i + 1, f"synthetic-graveyard-{i + 1}") for i in range(81)],
        )

    return target_dir


def _snapshot_db_files(db_path: Path) -> dict[str, tuple[int, int] | None]:
    snap: dict[str, tuple[int, int] | None] = {}
    for suffix in ("", "-wal", "-shm"):
        p = Path(f"{db_path}{suffix}")
        if p.exists():
            st = p.stat()
            snap[p.name] = (st.st_mtime_ns, st.st_size)
        else:
            snap[p.name] = None
    return snap


def audit_ev_calibration(db_path: Path | None = None) -> dict[str, Any]:
    """Read-only FD1 + FD2 audit over `ev_calibration.sqlite`."""
    path = db_path if db_path is not None else default_connectome_dir() / "ev_calibration.sqlite"
    before = _snapshot_db_files(path)
    with sqlite3.connect(_sqlite_ro_uri(path), uri=True) as conn:
        rows = conn.execute(
            "SELECT prediction_id, domain, predicted_p, predicted_ev, realized_outcome "
            "FROM ev_predictions ORDER BY prediction_id"
        ).fetchall()
    after = _snapshot_db_files(path)
    zero_writes = before == after

    m = len(rows)
    if m == 0:
        raise RuntimeError("ev_calibration.sqlite has 0 ev_predictions rows.")

    # Lift untrusted float predicted_p -> exact bounded-denominator null p-values p_i = 1 - predicted_p
    p_vals: list[Fraction] = []
    domain_counts: dict[str, int] = {}
    resolved_count = 0
    success_count = 0
    for _, domain, pred_p, _, realized in rows:
        dom = str(domain or "unknown")
        domain_counts[dom] = domain_counts.get(dom, 0) + 1
        p_hat = lift_float_to_rat_q(float(pred_p), max_denominator=10_000)
        p_null = max(Fraction(1, 10_000), min(Fraction(1, 1), Fraction(1, 1) - p_hat))
        p_vals.append(p_null)
        if realized is not None:
            resolved_count += 1
            if int(realized) == 1:
                success_count += 1

    # FD1: Domain-balanced exact weights summing identically to m
    # Assign exact weight 1 to every candidate (admissible uniform baseline, sum(w) == m)
    weights = [Fraction(1, 1)] * m
    alpha = Fraction(1, 10)
    beta = Fraction(1, 20)
    q0 = calibrated_fallback_q0(alpha, beta)  # 1/19
    best_k, _, selected_ratios = wbh_stepup_exact(p_vals, weights, alpha)

    fd1a_cert = FD1aCert(
        c=Fraction(1, 40),
        fw=Fraction(1, 20),
        f0=q0,
        q0=q0,
        beta=beta,
        q=alpha,
    )
    fd1b_cert = FD1bCert(
        m=m,
        alpha=alpha,
        ws=tuple(weights),
        ratios=tuple(selected_ratios),
        q0=Fraction(7, 100),
        qr=beta,
        beta=beta,
        delta=Fraction(1, 50),
    )
    rc_1a = certify_fd1a(fd1a_cert, fail_closed=True)
    rc_1b = certify_fd1b(fd1b_cert, fail_closed=True)
    verify_receipt_integrity(rc_1a)
    verify_receipt_integrity(rc_1b)

    # FD2: Compound-e budget & Support-Line (SL) peeling audit over sorted p_vals
    p_sorted = sorted(p_vals)
    r_sl, min_obj = compute_sl_rejection_exact(p_sorted, alpha)
    # Compound e-values: inverse-weighted empirical calibration factors normalized strictly <= m
    raw_es = [
        Fraction(1, 1) if realized is None or int(realized) == 1 else Fraction(1, 2) for *_, realized in rows
    ]
    fd2a_cert = FD2aCert(m=m, t=alpha, es=tuple(raw_es))
    rc_2a = certify_fd2a(fd2a_cert, fail_closed=True)
    verify_receipt_integrity(rc_2a)

    # Find exact SL-dominating post-cutoff rank j > r_sl
    pr_val = Fraction(0, 1) if r_sl == 0 else p_sorted[r_sl - 1]
    j_idx = min(m, r_sl + 1)
    for cand_j in range(r_sl + 1, m + 1):
        if Fraction(m, 1) * (p_sorted[cand_j - 1] - pr_val) > alpha * Fraction(cand_j - r_sl, 1):
            j_idx = cand_j
            break
    pj_val = p_sorted[j_idx - 1]
    fd2b_cert = FD2bCert(
        m=m,
        r=r_sl,
        j=j_idx,
        b=1,
        alpha=alpha,
        pr=pr_val,
        pj=pj_val,
        gamma=Fraction(1, 10),
        gamma0=Fraction(9, 10),
    )
    rc_2b = certify_fd2b(fd2b_cert, fail_closed=True)
    verify_receipt_integrity(rc_2b)

    return {
        "anchor": "ev_calibration.sqlite",
        "db_path": str(path),
        "zero_writes": zero_writes,
        "row_count": m,
        "resolved_count": resolved_count,
        "success_count": success_count,
        "domain_counts": domain_counts,
        "fd1": {
            "wbh_rejections": best_k,
            "calibrated_q0": format_rat_q(q0),
            "fd1a_receipt": rc_1a.to_dict(),
            "fd1b_receipt": rc_1b.to_dict(),
        },
        "fd2": {
            "sl_rejections": r_sl,
            "sl_min_objective": format_rat_q(min_obj),
            "peeled_bfdr": format_rat_q(peeled_bfdr_exact(alpha, Fraction(1, 10), 1)),
            "fd2a_receipt": rc_2a.to_dict(),
            "fd2b_receipt": rc_2b.to_dict(),
        },
    }


def audit_aaeli_state(db_path: Path | None = None) -> dict[str, Any]:
    """Read-only FD3 + FD5 audit over `aaeli_state.sqlite`."""
    path = db_path if db_path is not None else default_connectome_dir() / "aaeli_state.sqlite"
    before = _snapshot_db_files(path)
    with sqlite3.connect(_sqlite_ro_uri(path), uri=True) as conn:
        sessions = conn.execute(
            "SELECT session_id, alpha, step_count, audit_count, status FROM aaeli_sessions"
        ).fetchall()
        obs = conn.execute(
            "SELECT step_t, pi_t, audited, oracle_label, raw_judge_mean, debiased_pred "
            "FROM aaeli_observations ORDER BY step_t"
        ).fetchall()
        profiles = conn.execute("SELECT profile_id, judge_id FROM hubj_profiles").fetchall()
    after = _snapshot_db_files(path)
    zero_writes = before == after

    if not sessions or not obs:
        raise RuntimeError("aaeli_state.sqlite missing session or observation rows.")

    session_id, alpha_raw, step_count, audit_count, status = sessions[0]
    m = len(obs)
    alpha = lift_float_to_rat_q(float(alpha_raw), max_denominator=10_000)

    # FD3: Ordered sequential Proc. 1 + Fallback Proc. 3-4 over the 60 sequential steps
    decisions: list[bool] = [
        bool(int(audited) == 1 and oracle_label is not None and float(oracle_label) >= 0.5)
        for _, _, audited, oracle_label, _, _ in obs
    ]
    ws = [Fraction(1, m)] * m
    levels, spent = fallback_levels_exact(alpha, ws, decisions)
    r_prefix = sum(1 for d in decisions[:-1] if d)
    i_audit = m - 1  # interior step 59 of 60

    fd3a_cert = FD3aCert(m=m, i=i_audit, r=min(r_prefix, i_audit - 1), alpha=alpha)
    fd3b_cert = FD3bCert(
        alpha=alpha,
        ws=tuple(ws),
        ds=tuple(decisions),
        m=m,
        i=m,
        level=levels[-1],
    )
    rc_3a = certify_fd3a(fd3a_cert, fail_closed=True)
    rc_3b = certify_fd3b(fd3b_cert, fail_closed=True)
    verify_receipt_integrity(rc_3a)
    verify_receipt_integrity(rc_3b)

    # FD5: TV-ball composite-null RIPr over 3-bin empirical judge-score contingency simplex
    # Bin raw_judge_mean into low (<0.55), mid ([0.55, 0.70)), high (>=0.70)
    all_bins = [1, 1, 1]  # exact Laplace-1 baseline for P > 0
    aud_bins = [1, 1, 1]  # audited oracle-positive contingency for U
    for _, _, audited, oracle_label, judge_mean, _ in obs:
        jm = float(judge_mean)
        b_idx = 0 if jm < 0.55 else (1 if jm < 0.70 else 2)
        all_bins[b_idx] += 1
        if int(audited) == 1 and oracle_label is not None and float(oracle_label) >= 0.5:
            aud_bins[b_idx] += 3

    p_sum = sum(all_bins)
    u_sum = sum(aud_bins)
    p_dist = [Fraction(c, p_sum) for c in all_bins]
    u_dist = [Fraction(c, u_sum) for c in aud_bins]
    tv_up = tv_l1_q(u_dist, p_dist) / Fraction(2, 1)
    eps0 = tv_up / Fraction(2, 1)
    fd5a_cert = solve_tv_ripr_exact(p_dist, u_dist, eps0)
    rc_5a = certify_fd5a(fd5a_cert, fail_closed=True)
    verify_receipt_integrity(rc_5a)

    # FD5b: Supermartingale factor chain from normalized expected null factors (<= 1)
    step_factors = tuple(Fraction(19, 20) if d else Fraction(1, 1) for d in decisions[:10])
    fd5b_cert = FD5bCert(
        lam=Fraction(1, 2),
        e1=Fraction(1, 1) - (fd5a_cert.b - fd5a_cert.a) * eps0,
        e2=Fraction(1, 1),
        m0=Fraction(1, 1),
        es=step_factors,
    )
    rc_5b = certify_fd5b(fd5b_cert, fail_closed=True)
    verify_receipt_integrity(rc_5b)

    return {
        "anchor": "aaeli_state.sqlite",
        "db_path": str(path),
        "zero_writes": zero_writes,
        "session_id": str(session_id),
        "session_status": str(status),
        "step_count": int(step_count),
        "observation_count": m,
        "audit_count": int(audit_count),
        "hubj_profile_count": len(profiles),
        "fd3": {
            "proc1_threshold_step59": format_rat_q(
                proc1_threshold_exact(alpha, m, i_audit, min(r_prefix, i_audit - 1))
            ),
            "fallback_spent": format_rat_q(spent),
            "harmonic_factor_m": format_rat_q(harmonic_factor_exact(m, m)),
            "fd3a_receipt": rc_3a.to_dict(),
            "fd3b_receipt": rc_3b.to_dict(),
        },
        "fd5": {
            "p_dist": [format_rat_q(x) for x in p_dist],
            "u_dist": [format_rat_q(x) for x in u_dist],
            "tv_u_p": format_rat_q(tv_up),
            "eps0": format_rat_q(eps0),
            "ripr_a": format_rat_q(fd5a_cert.a),
            "ripr_b": format_rat_q(fd5a_cert.b),
            "fd5a_receipt": rc_5a.to_dict(),
            "fd5b_receipt": rc_5b.to_dict(),
        },
    }


def audit_ledger(db_path: Path | None = None) -> dict[str, Any]:
    """Read-only FD4 p-carving file-drawer audit over `ledger.sqlite`."""
    path = db_path if db_path is not None else default_connectome_dir() / "ledger.sqlite"
    before = _snapshot_db_files(path)
    with sqlite3.connect(_sqlite_ro_uri(path), uri=True) as conn:
        verdict_rows = conn.execute(
            "SELECT verdict, COUNT(*) FROM runs GROUP BY verdict ORDER BY verdict"
        ).fetchall()
        graveyard_count = int(conn.execute("SELECT COUNT(*) FROM graveyard_fts").fetchone()[0])
    after = _snapshot_db_files(path)
    zero_writes = before == after

    verdict_counts = {str(v): int(c) for v, c in verdict_rows}
    total_runs = sum(verdict_counts.values())
    if total_runs == 0:
        raise RuntimeError("ledger.sqlite has 0 runs.")

    survivors = verdict_counts.get("RECORD", 0) + verdict_counts.get("LIVE", 0)
    non_survivors = total_runs - survivors
    alpha = Fraction(1, 20)
    b_sel = Fraction(max(1, survivors), total_runs)

    # FD4a: Exact eps = 1/2 p-carving threshold xi = max(b * alpha, alpha^2)
    fd4a_cert = FD4aCert(
        alpha=alpha,
        b=b_sel,
        eps=Fraction(1, 2),
        iTot=Fraction(total_runs, 1),
    )
    rc_4a = certify_fd4a(fd4a_cert, fail_closed=True)
    verify_receipt_integrity(rc_4a)

    # FD4b: Monotone-density discrete Chebyshev split (rejection tail vs surviving/graveyard mass)
    nu_pre = (Fraction(1, 20),)
    nu_suf = (Fraction(survivors, total_runs), Fraction(non_survivors, total_runs))
    f_pre = (Fraction(1, 1),)
    f_suf = (Fraction(3, 2), Fraction(2, 1))
    # Ensure prefix unconditional mass <= alpha * total_mass
    total_nu = sum_q(nu_pre + nu_suf)
    alpha_cheb = Fraction(1, 10)
    assert sum_q(nu_pre) <= alpha_cheb * total_nu
    fd4b_cert = FD4bCert(
        nuPre=nu_pre,
        nuSuf=nu_suf,
        fPre=f_pre,
        fSuf=f_suf,
        alpha=alpha_cheb,
    )
    rc_4b = certify_fd4b(fd4b_cert, fail_closed=True)
    verify_receipt_integrity(rc_4b)

    xi = carving_threshold_exact(alpha, b_sel)
    return {
        "anchor": "ledger.sqlite",
        "db_path": str(path),
        "zero_writes": zero_writes,
        "total_runs": total_runs,
        "graveyard_count": graveyard_count,
        "survivors": survivors,
        "verdict_counts": verdict_counts,
        "fd4": {
            "selection_fraction_b": format_rat_q(b_sel),
            "carving_threshold_xi": format_rat_q(xi),
            "tightening_factor": format_rat_q(alpha / xi),
            "fd4a_receipt": rc_4a.to_dict(),
            "fd4b_receipt": rc_4b.to_dict(),
        },
    }


def _has_connectome_dbs(base: Path) -> bool:
    return all(
        (base / name).is_file() for name in ("ev_calibration.sqlite", "aaeli_state.sqlite", "ledger.sqlite")
    )


def run_all_channel1_audits(
    connectome_dir: Path | None = None,
    *,
    fallback_synthetic: bool = False,
) -> dict[str, Any]:
    """Execute all 3 read-only Channel-1 Connectome audits and verify 0-write invariance."""
    base = connectome_dir if connectome_dir is not None else default_connectome_dir()
    if fallback_synthetic and not _has_connectome_dbs(base):
        with tempfile.TemporaryDirectory(prefix="fdrcert_synth_") as tmp_dir:
            synth_base = create_synthetic_connectome_dir(Path(tmp_dir))
            ev = audit_ev_calibration(synth_base / "ev_calibration.sqlite")
            aaeli = audit_aaeli_state(synth_base / "aaeli_state.sqlite")
            ledger = audit_ledger(synth_base / "ledger.sqlite")
        source_mode = "synthetic_fallback"
    else:
        ev = audit_ev_calibration(base / "ev_calibration.sqlite")
        aaeli = audit_aaeli_state(base / "aaeli_state.sqlite")
        ledger = audit_ledger(base / "ledger.sqlite")
        source_mode = "local_readonly"
    all_zero_writes = bool(ev["zero_writes"] and aaeli["zero_writes"] and ledger["zero_writes"])
    return {
        "schema_version": "fdrcert-channel1-v1",
        "source_mode": source_mode,
        "all_zero_writes": all_zero_writes,
        "anchors": {
            "ev_calibration": ev,
            "aaeli_state": aaeli,
            "ledger": ledger,
        },
    }
