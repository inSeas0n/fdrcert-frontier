import FDRCert

/-! Negative Control 09 (`FD5a` / `BUG5a`):
MUST FAIL kernel verification (`rc = 1`): claims unclipped likelihood ratio `E = [8/5, 2/5]`
satisfies composite-null `e`-validity `E_R[E] ≤ 1` at `R = [3/5, 2/5] ∈ B_TV(P, 1/10)`. -/

open FDRCert.RatQ

theorem neg_09_fd5a_unclipped_lr_valid_false :
    le (dotQ [mkPos 3 5 (by decide), mkPos 2 5 (by decide)]
             [mkPos 8 5 (by decide), mkPos 2 5 (by decide)]) one := by
  decide
