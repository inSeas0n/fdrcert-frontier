import FDRCert

/-! Negative Control 13 (`FD7a` / `BUG7a`):
MUST FAIL kernel verification (`rc = 1`): claims naive multiplicative prior-ratio scaling
`p * 2` at `p = 3/5` remains bounded by `1`. -/

open FDRCert.RatQ

theorem neg_13_fd7a_naive_prob_scale_bounded_false :
    le (mul (mkPos 3 5 (by decide)) two) one := by
  decide
