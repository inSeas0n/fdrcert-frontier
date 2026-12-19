import FDRCert

/-! Negative Control 05 (`FD3a` / `BUG3a`):
MUST FAIL kernel verification (`rc = 1`): claims dropping `(m - r)(1 - α)` denominator
at `i = 2, r = 1, α = 1/10` still yields threshold strictly `< 1`. -/

open FDRCert.RatQ FDRCert.FD3

theorem neg_05_fd3a_dropped_denom_lt_one_false :
    lt (divPos (proc1Numer tenth 1) (mul (ofNat 2) tenth) (by decide)) one := by
  decide
