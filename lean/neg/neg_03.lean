import FDRCert

/-! Negative Control 03 (`FD2a` / `BUG2a`):
MUST FAIL kernel verification (`rc = 1`): claims over-budgeted compound `e`-values `[3/2, 3/2]`
(`m = 2`) satisfy null CDF sum bound `∑ min(1, e_i t) ≤ m * t` at `t = 1/2`. -/

open FDRCert.RatQ FDRCert.FD2

theorem neg_03_fd2a_overbudget_compound_e_false :
    le (sumQ ([mkPos 3 2 (by decide), mkPos 3 2 (by decide)].map (fun e => nullCdfFromE e half)))
       (mul (ofNat 2) half) := by
  decide
