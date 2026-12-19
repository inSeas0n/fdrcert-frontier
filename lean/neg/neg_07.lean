import FDRCert

/-! Negative Control 07 (`FD4a` / `BUG4a`):
MUST FAIL kernel verification (`rc = 1`): claims naive unadjusted `ξ = α = 1/10`
satisfies exact `ε = 1/2` `p`-carving bound `≤ max(b α, α^2)` at `b = 1/2`. -/

open FDRCert.RatQ FDRCert.FD4

theorem neg_07_fd4a_naive_unadjusted_alpha_false :
    le tenth (carvingThresh tenth half) := by
  decide
