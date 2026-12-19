import FDRCert

/-! Negative Control 06 (`FD3b` / `BUG3b`):
MUST FAIL kernel verification (`rc = 1`): claims non-reset fallback carrying `L_1` across
`D_1 = 0` (`w = [1/2, 1/2], α = 1/10`) conserves total spent mass `≤ α`. -/

open FDRCert.RatQ

theorem neg_06_fd3b_nonreset_fallback_conserves_alpha_false :
    le (add (mul tenth half) (add (mul tenth half) (mul tenth half))) tenth := by
  decide
