import FDRCert.RatQ

/-!
# FDRCert.FD3_OrderedFallback — Ordered Sequential Rejection-Count & Fallback Procedures (`arXiv:2611.20490`)

Pure-`Init` constructive formalization of Pillar 3 (`FD3a` + `FD3b`):
- `FD3a` (`Def. 1`, `Eq. 3`, `Thm. 1`, `Cor. 1`): Procedure 1 ordered rejection-count threshold
  `α̃_i(r) = (r + 1) α / (i α + (m - r)(1 - α))` has strictly positive denominator, lies strictly
  in `(0, 1)`, decreases strictly in position `i`, and increases strictly in rejection count `r`.
- `FD3b` (`Eq. 1`, `Eq. 5`, `Proc. 3–4`, `Thm. 3–4`): recursive fallback `L_1 = α ω_1`,
  `L_i = α ω_i + D_{i-1} L_{i-1}` satisfies exact mass conservation
  `∑ (1 - D_i) L_i + D_m L_m = α` and `L_i ≤ α`, while arbitrary-dependence harmonic factor
  `c_i = 1 + H_m - H_{m - i + 1} ≥ 1` shrinks `L_i / c_i ≤ L_i`.
- Refuted failure modes `BUG3a` (dropped `(m - r)(1 - α)` denominator yielding threshold `≥ 1`)
  and `BUG3b` (failing to reset `L_i` after `D_{i-1} = 0`, leaking total `α` budget).
-/

namespace FDRCert
namespace FD3

open RatQ

/-- Procedure 1 numerator `(r + 1) * α` (`Eq. 3`). -/
def proc1Numer (alpha : RatQ) (r : Nat) : RatQ :=
  mul (ofNat (r + 1)) alpha

/-- Procedure 1 denominator `i * α + (m - r) * (1 - α)` (`Eq. 3`). -/
def proc1Denom (alpha : RatQ) (m i r : Nat) : RatQ :=
  add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha))

/-- Procedure 1 denominator is strictly positive whenever `α ∈ (0, 1)`, `1 ≤ i`, and `r < m`. -/
theorem fd3a_proc1_denom_pos (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hrm : r < m) :
    lt zero (proc1Denom alpha m i r) := by
  have hi_pos : lt zero (ofNat i) := ofNat_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hi)
  have hmr_pos : lt zero (ofNat (m - r)) := ofNat_pos (Nat.sub_pos_of_lt hrm)
  have h1ma_pos : lt zero (sub one alpha) := (sub_pos_iff one alpha).mpr hα1
  have ht1 : lt zero (mul (ofNat i) alpha) := mul_pos hi_pos hα0
  have ht2 : lt zero (mul (ofNat (m - r)) (sub one alpha)) := mul_pos hmr_pos h1ma_pos
  have hsum := add_lt_add_of_lt_of_le ht1 (le_of_lt ht2)
  exact lt_of_eqv_left (add_zero zero).symm hsum

/-- Exact Procedure 1 threshold `α̃_i(r) = (r + 1) α / (i α + (m - r)(1 - α))`. -/
def proc1Thresh (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hrm : r < m) : RatQ :=
  divPos (proc1Numer alpha r) (proc1Denom alpha m i r)
    (fd3a_proc1_denom_pos alpha m i r hα0 hα1 hi hrm)

/-- Helper: `a / b < c / d ↔ a * d < c * b` for positive denominators `b, d > 0`. -/
private theorem divPos_lt_divPos_iff {a b c d : RatQ} (hb : lt zero b) (hd : lt zero d) :
    lt (divPos a b hb) (divPos c d hd) ↔ lt (mul a d) (mul c b) := by
  constructor
  · intro h
    have h1 := (divPos_lt_iff hb).mp h
    have h2 : lt (mul a d) (mul (mul (divPos c d hd) b) d) := mul_lt_mul_of_pos_right hd h1
    have hr : eqv (mul (mul (divPos c d hd) b) d) (mul c b) := by
      have e1 := mul_assoc (divPos c d hd) b d
      have e2 := mul_eqv_mul (eqv_refl (divPos c d hd)) (mul_comm b d)
      have e3 := (mul_assoc (divPos c d hd) d b).symm
      have e4 := mul_eqv_mul (mul_divPos_cancel c d hd) (eqv_refl b)
      exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))
    exact lt_of_eqv_right h2 hr
  · intro h
    have hr : eqv (mul c b) (mul (mul (divPos c d hd) b) d) := by
      have e1 := mul_eqv_mul (mul_divPos_cancel c d hd).symm (eqv_refl b)
      have e2 := mul_assoc (divPos c d hd) d b
      have e3 := mul_eqv_mul (eqv_refl (divPos c d hd)) (mul_comm d b)
      have e4 := (mul_assoc (divPos c d hd) b d).symm
      exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))
    have h1 : lt (mul a d) (mul (mul (divPos c d hd) b) d) := lt_of_eqv_right h hr
    have h2 : lt a (mul (divPos c d hd) b) := lt_of_mul_lt_mul_right_pos hd h1
    exact (divPos_lt_iff hb).mpr h2

/-- `FD3a` (`Eq. 3`): `α̃_i(r) > 0` strictly. -/
theorem fd3a_proc1_strict_pos (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hrm : r < m) :
    lt zero (proc1Thresh alpha m i r hα0 hα1 hi hrm) := by
  unfold proc1Thresh
  have hnum : lt zero (proc1Numer alpha r) := mul_pos (ofNat_pos (Nat.succ_pos r)) hα0
  exact divPos_pos hnum (fd3a_proc1_denom_pos alpha m i r hα0 hα1 hi hrm)

/-- `FD3a` (`Eq. 3`): for `1 ≤ i ≤ m - 1` and `r ≤ i - 1` (i.e. `r + 1 ≤ i`, `r < m`),
    `α̃_i(r) < 1` strictly. -/
theorem fd3a_proc1_strict_lt_one (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hri : r + 1 ≤ i) (hrm : r < m) :
    lt (proc1Thresh alpha m i r hα0 hα1 hi hrm) one := by
  unfold proc1Thresh
  apply (divPos_lt_iff (fd3a_proc1_denom_pos alpha m i r hα0 hα1 hi hrm)).mpr
  have h1 : le (mul (ofNat (r + 1)) alpha) (mul (ofNat i) alpha) :=
    mul_le_mul_of_nonneg_right (le_of_lt hα0) (ofNat_le_ofNat hri)
  have ht2 : lt zero (mul (ofNat (m - r)) (sub one alpha)) :=
    mul_pos (ofNat_pos (Nat.sub_pos_of_lt hrm)) ((sub_pos_iff one alpha).mpr hα1)
  have h2 : lt (mul (ofNat (r + 1)) alpha) (proc1Denom alpha m i r) := by
    have hadd := add_lt_add_of_le_of_lt h1 ht2
    exact lt_of_eqv_left (add_zero _).symm hadd
  exact lt_of_eqv_right h2 (one_mul _).symm

/-- `FD3a` (`Thm. 1`): Procedure 1 threshold decreases strictly in position (`α̃_{i+1}(r) < α̃_i(r)`). -/
theorem fd3a_proc1_decreases_in_pos (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hrm : r < m) :
    lt (proc1Thresh alpha m (i + 1) r hα0 hα1 (Nat.le_trans hi (Nat.le_succ i)) hrm)
       (proc1Thresh alpha m i r hα0 hα1 hi hrm) := by
  unfold proc1Thresh
  apply (divPos_lt_divPos_iff _ _).mpr
  have hnum : lt zero (proc1Numer alpha r) := mul_pos (ofNat_pos (Nat.succ_pos r)) hα0
  have hd_lt : lt (proc1Denom alpha m i r) (proc1Denom alpha m (i + 1) r) := by
    unfold proc1Denom
    have hi_lt : lt (ofNat i) (ofNat (i + 1)) := ofNat_lt_ofNat (Nat.lt_succ_self i)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hα0 hi_lt) (le_refl _)
  exact mul_lt_mul_of_pos_left hnum hd_lt

/-- `FD3a` (`Thm. 1`): Procedure 1 threshold increases strictly in rejection count
    (`α̃_i(r) < α̃_i(r + 1)` for `r + 1 < m`, hence in particular at position `i + 1`). -/
theorem fd3a_proc1_increases_in_rej (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hr1m : r + 1 < m) :
    lt (proc1Thresh alpha m i r hα0 hα1 hi (Nat.lt_trans (Nat.lt_succ_self r) hr1m))
       (proc1Thresh alpha m i (r + 1) hα0 hα1 hi hr1m) := by
  unfold proc1Thresh
  apply (divPos_lt_divPos_iff _ _).mpr
  unfold proc1Numer proc1Denom
  have hr_lt : lt (ofNat (r + 1)) (ofNat (r + 2)) := ofNat_lt_ofNat (Nat.lt_succ_self (r + 1))
  have hr_pos : lt zero (ofNat (r + 1)) := ofNat_pos (Nat.succ_pos r)
  have h1ma_pos : lt zero (sub one alpha) := (sub_pos_iff one alpha).mpr hα1
  have hia_pos : lt zero (mul (ofNat i) alpha) :=
    mul_pos (ofNat_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)) hα0
  have hmr_lt : m - (r + 1) < m - r := by
    have hpos : 0 < m - r := Nat.sub_pos_of_lt (Nat.lt_trans (Nat.lt_succ_self r) hr1m)
    rw [Nat.sub_succ]
    exact Nat.pred_lt (Nat.ne_of_gt hpos)
  have hmr_q_lt : lt (ofNat (m - (r + 1))) (ofNat (m - r)) := ofNat_lt_ofNat hmr_lt
  have ht2_lt : lt (mul (ofNat (m - (r + 1))) (sub one alpha))
                   (mul (ofNat (m - r)) (sub one alpha)) :=
    mul_lt_mul_of_pos_right h1ma_pos hmr_q_lt
  have hden_lt : lt (add (mul (ofNat i) alpha) (mul (ofNat (m - (r + 1))) (sub one alpha)))
                    (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha))) :=
    add_lt_add_of_le_of_lt (le_refl _) ht2_lt
  have hden1_pos : lt zero (add (mul (ofNat i) alpha) (mul (ofNat (m - (r + 1))) (sub one alpha))) :=
    fd3a_proc1_denom_pos alpha m i (r + 1) hα0 hα1 hi hr1m
  have hprod1 : lt (mul (ofNat (r + 1)) (add (mul (ofNat i) alpha) (mul (ofNat (m - (r + 1))) (sub one alpha))))
                   (mul (ofNat (r + 1)) (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha)))) :=
    mul_lt_mul_of_pos_left hr_pos hden_lt
  have hden0_pos : lt zero (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha))) :=
    fd3a_proc1_denom_pos alpha m i r hα0 hα1 hi (Nat.lt_trans (Nat.lt_succ_self r) hr1m)
  have hprod2 : lt (mul (ofNat (r + 1)) (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha))))
                   (mul (ofNat (r + 2)) (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha)))) :=
    mul_lt_mul_of_pos_right hden0_pos hr_lt
  have hcore := mul_lt_mul_of_pos_left hα0 (lt_trans hprod1 hprod2)
  -- Reassociate `α * ((k) * D) = (k * α) * D`
  have el : eqv (mul (mul (ofNat (r + 1)) alpha)
                     (add (mul (ofNat i) alpha) (mul (ofNat (m - (r + 1))) (sub one alpha))))
                (mul alpha (mul (ofNat (r + 1))
                     (add (mul (ofNat i) alpha) (mul (ofNat (m - (r + 1))) (sub one alpha))))) :=
    eqv_trans (mul_eqv_mul (mul_comm (ofNat (r + 1)) alpha) (eqv_refl _))
              (mul_assoc alpha (ofNat (r + 1)) _)
  have er : eqv (mul alpha (mul (ofNat (r + 2))
                     (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha)))))
                (mul (mul (ofNat (r + 2)) alpha)
                     (add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha)))) :=
    eqv_trans (mul_assoc alpha (ofNat (r + 2)) _).symm
              (mul_eqv_mul (mul_comm alpha (ofNat (r + 2))) (eqv_refl _))
  exact lt_of_eqv_left el (lt_of_eqv_right hcore er)

/-- Recursive fallback spent mass `∑ (1 - D_i) L_i + D_m L_m` starting from carry `C` (`Eq. 1`/`5`). -/
def fallbackSpent (alpha carry : RatQ) : List RatQ → List Bool → RatQ
  | [], _ => carry
  | _, [] => carry
  | w :: ws, d :: ds =>
      let level := add (mul alpha w) carry
      if d then fallbackSpent alpha level ws ds
      else add level (fallbackSpent alpha zero ws ds)

/-- Recursive fallback threshold levels `[L_1, ..., L_m]` (`Proc. 3`). -/
def fallbackLevels (alpha carry : RatQ) : List RatQ → List Bool → List RatQ
  | [], _ => []
  | _, [] => []
  | w :: ws, d :: ds =>
      let level := add (mul alpha w) carry
      level :: fallbackLevels alpha (if d then level else zero) ws ds

/-- Exact inductive invariant: `fallbackSpent α C ws ds = C + α * ∑ ws`. -/
theorem fd3b_fallback_spent_invariant (alpha : RatQ) :
    ∀ (carry : RatQ) (ws : List RatQ) (ds : List Bool),
      ws.length = ds.length →
      eqv (fallbackSpent alpha carry ws ds) (add carry (mul alpha (sumQ ws)))
  | carry, [], [], _ => by
      unfold fallbackSpent sumQ
      exact (eqv_trans (add_eqv_add (eqv_refl carry) (mul_zero alpha)) (add_zero carry)).symm
  | carry, w :: ws, d :: ds, hlen => by
      have hlen' : ws.length = ds.length := Nat.succ.inj hlen
      unfold fallbackSpent sumQ
      cases d
      · simp only
        have ih := fd3b_fallback_spent_invariant alpha zero ws ds hlen'
        have ih0 : eqv (fallbackSpent alpha zero ws ds) (mul alpha (sumQ ws)) :=
          eqv_trans ih (zero_add _)
        have hstep1 : eqv (add (add (mul alpha w) carry) (fallbackSpent alpha zero ws ds))
                          (add (add carry (mul alpha w)) (mul alpha (sumQ ws))) :=
          add_eqv_add (add_comm (mul alpha w) carry) ih0
        have hstep2 : eqv (add (add carry (mul alpha w)) (mul alpha (sumQ ws)))
                          (add carry (add (mul alpha w) (mul alpha (sumQ ws)))) :=
          add_assoc carry (mul alpha w) (mul alpha (sumQ ws))
        have hstep3 : eqv (add carry (add (mul alpha w) (mul alpha (sumQ ws))))
                          (add carry (mul alpha (add w (sumQ ws)))) :=
          add_eqv_add (eqv_refl carry) (mul_add_left alpha w (sumQ ws)).symm
        exact eqv_trans hstep1 (eqv_trans hstep2 hstep3)
      · simp only
        have ih := fd3b_fallback_spent_invariant alpha (add (mul alpha w) carry) ws ds hlen'
        have hstep1 : eqv (add (add (mul alpha w) carry) (mul alpha (sumQ ws)))
                          (add (add carry (mul alpha w)) (mul alpha (sumQ ws))) :=
          add_eqv_add (add_comm (mul alpha w) carry) (eqv_refl _)
        have hstep2 : eqv (add (add carry (mul alpha w)) (mul alpha (sumQ ws)))
                          (add carry (add (mul alpha w) (mul alpha (sumQ ws)))) :=
          add_assoc carry (mul alpha w) (mul alpha (sumQ ws))
        have hstep3 : eqv (add carry (add (mul alpha w) (mul alpha (sumQ ws))))
                          (add carry (mul alpha (add w (sumQ ws)))) :=
          add_eqv_add (eqv_refl carry) (mul_add_left alpha w (sumQ ws)).symm
        exact eqv_trans ih (eqv_trans hstep1 (eqv_trans hstep2 hstep3))

/-- `FD3b` (`Eq. 1`/`5`, `Proc. 3`): exact fallback mass conservation
    `∑_{i=1}^m (1 - D_i) L_i + D_m L_m = α` whenever `∑ ω_i = 1`. -/
theorem fd3b_fallback_mass_conservation (alpha : RatQ) (ws : List RatQ) (ds : List Bool)
    (hlen : ws.length = ds.length) (hwsum : eqv (sumQ ws) one) :
    eqv (fallbackSpent alpha zero ws ds) alpha := by
  have hinv := fd3b_fallback_spent_invariant alpha zero ws ds hlen
  have h1 : eqv (add zero (mul alpha (sumQ ws))) (mul alpha (sumQ ws)) := zero_add _
  have h2 : eqv (mul alpha (sumQ ws)) alpha :=
    eqv_trans (mul_eqv_mul (eqv_refl alpha) hwsum) (mul_one alpha)
  exact eqv_trans hinv (eqv_trans h1 h2)

/-- Inductive bound: every fallback level `L_i` is bounded by `carry + α * ∑ ws`. -/
theorem fd3b_fallback_levels_le_budget (alpha : RatQ) (hα : le zero alpha) :
    ∀ (carry : RatQ) (ws : List RatQ) (ds : List Bool),
      le zero carry →
      ws.length = ds.length →
      (∀ w ∈ ws, le zero w) →
      ∀ L ∈ fallbackLevels alpha carry ws ds, le L (add carry (mul alpha (sumQ ws)))
  | _, [], [], _, _, _, _, hmem => by cases hmem
  | carry, w :: ws, d :: ds, hc, hlen, hw, L, hmem => by
      have hlen' : ws.length = ds.length := Nat.succ.inj hlen
      have hw0 : le zero w := hw w (List.mem_cons_self ..)
      have hws_nn : ∀ x ∈ ws, le zero x := fun x hx => hw x (List.mem_cons_of_mem w hx)
      have hsum_ws : le zero (sumQ ws) := sumQ_nonneg ws hws_nn
      have haw_nn : le zero (mul alpha w) := mul_nonneg hα hw0
      have haws_nn : le zero (mul alpha (sumQ ws)) := mul_nonneg hα hsum_ws
      have hlevel_nn : le zero (add (mul alpha w) carry) :=
        le_of_eqv_left (add_zero zero).symm (add_le_add haw_nn hc)
      have hbudget_eq : eqv (add (add (mul alpha w) carry) (mul alpha (sumQ ws)))
                            (add carry (mul alpha (add w (sumQ ws)))) := by
        have e1 := add_eqv_add (add_comm (mul alpha w) carry) (eqv_refl (mul alpha (sumQ ws)))
        have e2 := add_assoc carry (mul alpha w) (mul alpha (sumQ ws))
        have e3 := add_eqv_add (eqv_refl carry) (mul_add_left alpha w (sumQ ws)).symm
        exact eqv_trans e1 (eqv_trans e2 e3)
      unfold fallbackLevels at hmem
      cases hmem with
      | head =>
          unfold sumQ
          have hle1 : le (add (mul alpha w) carry)
                         (add (add (mul alpha w) carry) (mul alpha (sumQ ws))) :=
            le_of_eqv_left (add_zero _).symm (add_le_add (le_refl _) haws_nn)
          exact le_of_eqv_right hle1 hbudget_eq
      | tail _ htail =>
          unfold sumQ
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte] at htail
            have ih := fd3b_fallback_levels_le_budget alpha hα zero ws ds (le_refl zero) hlen' hws_nn L htail
            have hle_zero : le (add zero (mul alpha (sumQ ws)))
                               (add (add (mul alpha w) carry) (mul alpha (sumQ ws))) :=
              add_le_add hlevel_nn (le_refl _)
            exact le_of_eqv_right (le_trans ih hle_zero) hbudget_eq
          · simp only [↓reduceIte] at htail
            have ih := fd3b_fallback_levels_le_budget alpha hα (add (mul alpha w) carry) ws ds
              hlevel_nn hlen' hws_nn L htail
            exact le_of_eqv_right ih hbudget_eq

/-- `FD3b` corollary: when `∑ ω_i = 1`, `ω_i ≥ 0`, `α ≥ 0`, every fallback level satisfies `L_i ≤ α`. -/
theorem fd3b_fallback_level_le_alpha (alpha : RatQ) (ws : List RatQ) (ds : List Bool)
    (hα : le zero alpha) (hlen : ws.length = ds.length)
    (hw : ∀ w ∈ ws, le zero w) (hwsum : eqv (sumQ ws) one) :
    ∀ L ∈ fallbackLevels alpha zero ws ds, le L alpha := by
  intro L hL
  have h1 := fd3b_fallback_levels_le_budget alpha hα zero ws ds (le_refl zero) hlen hw L hL
  have h2 : eqv (add zero (mul alpha (sumQ ws))) alpha :=
    eqv_trans (zero_add _) (eqv_trans (mul_eqv_mul (eqv_refl alpha) hwsum) (mul_one alpha))
  exact le_of_eqv_right h1 h2

/-- Arbitrary-dependence harmonic factor `c_i = 1 + H_m - H_{m - i + 1}` (`Proc. 4`). -/
def harmonicFactor (m i : Nat) : RatQ :=
  add one (sub (harmonicQ m) (harmonicQ (m - i + 1)))

/-- `FD3b` (`Proc. 4`): for `1 ≤ i ≤ m`, `c_i ≥ 1` and `c_i > 0`. -/
theorem fd3b_harmonic_factor_ge_one (m i : Nat) (hi1 : 1 ≤ i) (him : i ≤ m) :
    le one (harmonicFactor m i) ∧ lt zero (harmonicFactor m i) := by
  have hsub_le : m - i + 1 ≤ m := by
    have h1 : m - i + i = m := Nat.sub_add_cancel him
    exact Nat.le_trans (Nat.add_le_add_left hi1 (m - i)) (Nat.le_of_eq h1)
  have hmono : le (harmonicQ (m - i + 1)) (harmonicQ m) := harmonicQ_mono hsub_le
  have hdiff : le zero (sub (harmonicQ m) (harmonicQ (m - i + 1))) := (sub_nonneg_iff _ _).mpr hmono
  have hge1 : le one (harmonicFactor m i) :=
    le_of_eqv_left (add_zero one).symm (add_le_add (le_refl one) hdiff)
  have h01 : lt zero one := by decide
  exact ⟨hge1, lt_of_lt_of_le h01 hge1⟩

/-- `FD3b` (`Proc. 4`): harmonic shrinkage satisfies `L / c_i ≤ L` for any `L ≥ 0`. -/
theorem fd3b_harmonic_shrinkage (L : RatQ) (m i : Nat)
    (hL : le zero L) (hi1 : 1 ≤ i) (him : i ≤ m) :
    le (divPos L (harmonicFactor m i) (fd3b_harmonic_factor_ge_one m i hi1 him).2) L := by
  have hc := fd3b_harmonic_factor_ge_one m i hi1 him
  apply (divPos_le_iff hc.2).mpr
  have h1 : le (mul L one) (mul L (harmonicFactor m i)) := mul_le_mul_of_nonneg_left hL hc.1
  exact le_of_eqv_left (mul_one L).symm h1

/-- Constructive refutation of `BUG3a`: dropping `(m - r)(1 - α)` at `r = i - 1` (`i = 2, r = 1, α = 1/10`)
    yields threshold `(r + 1)α / (i α) = 1 ≥ 1`. -/
theorem bug3a_dropped_denom_ge_one :
    le one (divPos (proc1Numer tenth 1) (mul (ofNat 2) tenth) (by decide)) := by
  decide

/-- Constructive refutation of `BUG3b`: failing to reset `L_1` after `D_1 = 0` (`w = [1/2, 1/2], α = 1/10`)
    leaks total spent mass `(1/20) + (2/20) = 3/20 > 1/10 = α`. -/
theorem bug3b_nonreset_fallback_leaks_alpha :
    lt tenth (add (mul tenth half) (add (mul tenth half) (mul tenth half))) := by
  decide

end FD3
end FDRCert
