import FDRCert

/-! Negative Control 04 (`FD2b` / `BUG2b`):
MUST FAIL kernel verification (`rc = 1`): claims `Prop. 3.3` finite-sample inflation
`1 - (1 - α)^2` stays `≤ α` at `α = 1/10`. -/

open FDRCert.RatQ FDRCert.FD2

theorem neg_04_fd2b_prop33_no_inflation_false :
    le (prop33Inflation tenth 2) tenth := by
  decide
