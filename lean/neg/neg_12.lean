import FDRCert

/-! Negative Control 12 (`FD6b` / `BUG6b`):
MUST FAIL kernel verification (`rc = 1`): claims a pure `ETD@10 ≥ 5/4` gate retains the
`PINK1`-style high-confidence singleton shortlist (`ETD@10 = 43/100`). -/

open FDRCert.RatQ
open FDRCert.FD6

theorem neg_12_fd6b_pure_etd_rescues_singleton_false :
    leB (mkPos 5 4 (by decide)) (etdAtK pink1Shortlist 10) = true := by
  decide
