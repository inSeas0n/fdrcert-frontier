import FDRCert

/-! Negative Control 16 (`FD8b` / `BUG8b`):
MUST FAIL kernel verification (`rc = 1`): claims forged overselection `R_sel = 12 > M = 10`
keeps `bbStage2Level (1/20) 12 10` bounded by `q = 1/20`. -/

open FDRCert.RatQ
open FDRCert.FD8

theorem neg_16_fd8b_overselect_family_bounded_false :
    le (bbStage2Level twentieth 12 10 (by decide)) twentieth := by
  decide
