import FDRCert

/-! Negative Control 01 (`FD1a` / `BUG1a`):
MUST FAIL kernel verification (`rc = 1`): claims uncalibrated fallback `f_0 = q = 1/10`
with `c = β = 1/20, f_w = 1` satisfies mixture risk bound `mixtureRisk c fw f0 ≤ q`. -/

open FDRCert.RatQ FDRCert.FD1

theorem neg_01_fd1a_uncalibrated_fallback_false :
    le (mixtureRisk twentieth one tenth) tenth := by
  decide
