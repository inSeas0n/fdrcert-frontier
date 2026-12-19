import FDRCert

/-! Negative Control 10 (`FD5b` / `BUG5b`):
MUST FAIL kernel verification (`rc = 1`): claims mismatched `(a, b)` thresholds yielding
`R_U = [7/10, 2/5]` satisfy exact `RIPr` normalization `∑ R_U = 1`. -/

open FDRCert.RatQ

theorem neg_10_fd5b_mismatched_ab_normalized_false :
    eqv (sumQ [mkPos 7 10 (by decide), mkPos 2 5 (by decide)]) one := by
  decide
