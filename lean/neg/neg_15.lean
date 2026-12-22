import FDRCert

/-! Negative Control 15 (`FD8a` / `BUG8a`):
MUST FAIL kernel verification (`rc = 1`): claims unadjusted Stage-2 threshold `q = 1/20`
is bounded by the Benjamini–Bogomolov selective level `bbStage2Level (1/20) 2 10 = 1/100`. -/

open FDRCert.RatQ
open FDRCert.FD8

theorem neg_15_fd8a_unadjusted_stage2_valid_false :
    le twentieth (bbStage2Level twentieth 2 10 (by decide)) := by
  decide
