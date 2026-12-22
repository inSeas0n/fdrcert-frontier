import FDRCert

/-! Negative Control 14 (`FD7b` / `BUG7b`):
MUST FAIL kernel verification (`rc = 1`): claims hard-filter zeroing of a cognate score `4/5`
satisfies the bounded soft-rerank perturbation envelope `|0 - 4/5| ≤ 2 * (1/4)`. -/

open FDRCert.RatQ

theorem neg_14_fd7b_hard_filter_bounded_margin_false :
    le (absQ (sub zero (mkPos 4 5 (by decide)))) (mul two quarter) := by
  decide
