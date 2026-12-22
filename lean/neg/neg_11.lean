import FDRCert

/-! Negative Control 11 (`FD6a` / `BUG6a`):
MUST FAIL kernel verification (`rc = 1`): claims uncalibrated overconfident scores `[3/2, 6/5]`
at `k = 2` satisfy `ETD@2 ≤ 2`. -/

open FDRCert.RatQ
open FDRCert.FD6

theorem neg_11_fd6a_uncalibrated_etd_bounded_false :
    le (etdAtK [mkPos 3 2 (by decide), mkPos 6 5 (by decide)] 2) (ofNat 2) := by
  decide
