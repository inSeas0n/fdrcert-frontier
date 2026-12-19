import FDRCert

/-! Negative Control 08 (`FD4b` / `BUG4b`):
MUST FAIL kernel verification (`rc = 1`): claims decreasing null density `f = [3, 1]`
with weights `ν = [1, 1]` still satisfies Chebyshev dominance. -/

open FDRCert.RatQ

theorem neg_08_fd4b_decreasing_density_chebyshev_false :
    le (mul (dotQ [one] [ofNat 3]) (sumQ [one, one]))
       (mul (sumQ [one]) (dotQ [one, one] [ofNat 3, one])) := by
  decide
