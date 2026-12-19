import FDRCert

/-! Negative Control 02 (`FD1b` / `BUG1b`):
MUST FAIL kernel verification (`rc = 1`): claims inflated weights `ws = [3/2, 3/2]`
satisfy admissible weight-budget conservation `∑ w_i = 2`. -/

open FDRCert.RatQ

theorem neg_02_fd1b_inflated_weight_budget_false :
    eqv (sumQ [mkPos 3 2 (by decide), mkPos 3 2 (by decide)]) (ofNat 2) := by
  decide
