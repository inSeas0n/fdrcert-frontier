import FDRCert.RatQ

/-!
# FDRCert.FD2_CompoundSL — Compound-p Support-Line Local FDR & Subset Peeling (`arXiv:2611.24555`)

Pure-`Init` constructive formalization of Pillar 2 (`FD2a` + `FD2b`):
- `FD2a` (`Def. 1.1`, `Def. 2.1`, `Def. 2.3`, `Prop. 2.2`, `Prop. 2.4`): non-negative compound
  `e`-values satisfying `∑_{i∈N_0} e_i ≤ m` induce density-compound `p`-values with null CDFs
  `F_0^(i)(t) = min(1, e_i t)` obeying `∑ F_0^(i)(t) ≤ m t` and non-negative complementary mass
  `m t - ∑ F_0^(i)(t) ≥ 0`.
- `FD2b` (`Eq. 4`, `Prop. 3.3`, `Thm. 3.4`): Support-Line (`SL`) discrete local-FDR slope
  optimality `(P_(j) - P_(r)) m > α (j - r)`, exact `Thm. 3.4` subset-peeling `bFDR` tightening
  `b α + α / (1 - γ) < α / (1 - γ_{N_0})`, and `Prop. 3.3` finite-sample inflation
  `1 - (1 - α)^k > α` for `k ≥ 2`.
- Refuted failure modes `BUG2a` (over-budgeted compound `e`-weights) and `BUG2b` (`Prop. 3.3`
  finite-sample inflation under unpeeled concentrated null).
-/

namespace FDRCert
namespace FD2

open RatQ

/-- Null CDF `F_0^(i)(t) = min(1, e_i * t)` induced by compound `e`-value `e_i`. -/
def nullCdfFromE (e t : RatQ) : RatQ :=
  minQ one (mul e t)

/-- Cleared-denominator Support-Line (`SL`) objective `m * P_(k) - α * k` (`Eq. 4`). -/
def slObjective (p alpha : RatQ) (k m : Nat) : RatQ :=
  sub (mul (ofNat m) p) (mul alpha (ofNat k))

/-- Subset-peeled `bFDR` upper bound `b * α + α / (1 - γ)` (`Thm. 3.4`). -/
def peeledBFDR (alpha gamma : RatQ) (b : Nat) (hgamma : lt gamma one) : RatQ :=
  add (mul (ofNat b) alpha) (divPos alpha (sub one gamma) ((sub_pos_iff one gamma).mpr hgamma))

/-- Unpeeled `bFDR` upper bound `α / (1 - γ_0)` (`Thm. 3.4` with `B = ∅`). -/
def unpeeledBFDR (alpha gamma0 : RatQ) (hgamma0 : lt gamma0 one) : RatQ :=
  divPos alpha (sub one gamma0) ((sub_pos_iff one gamma0).mpr hgamma0)

/-- Finite-sample `Prop. 3.3` inflation expression `1 - (1 - α)^k`. -/
def prop33Inflation (alpha : RatQ) (k : Nat) : RatQ :=
  sub one (powQ (sub one alpha) k)

/-- Pointwise bound: `F_0^(i)(t) = min(1, e_i t) ≤ e_i t` and `≤ 1`. -/
theorem fd2a_null_cdf_bounds (e t : RatQ) (he : le zero e) (ht : le zero t) :
    le zero (nullCdfFromE e t) ∧ le (nullCdfFromE e t) (mul e t) ∧ le (nullCdfFromE e t) one := by
  have h1 : le zero one := by decide
  have h2 : le zero (mul e t) := mul_nonneg he ht
  exact ⟨le_minQ h1 h2, minQ_le_right one (mul e t), minQ_le_left one (mul e t)⟩

/-- `FD2a` (`Prop. 2.2` / `Prop. 2.4`): compound `e`-budget `∑_{i∈N_0} e_i ≤ m` forces
    `∑_{i∈N_0} min(1, e_i t) ≤ m * t` for all `t ∈ [0, 1]`. -/
theorem fd2a_compound_e_cdf_sum_le_mt (es : List RatQ) (m : Nat) (t : RatQ)
    (ht0 : le zero t) (hbudget : le (sumQ es) (ofNat m)) :
    le (sumQ (es.map (fun e => nullCdfFromE e t))) (mul (ofNat m) t) := by
  have h1 : le (sumQ (es.map (fun e => nullCdfFromE e t)))
               (sumQ (es.map (fun e => mul e t))) :=
    sumQ_le_sumQ_map (fun e => nullCdfFromE e t) (fun e => mul e t) es
      (fun e _ => minQ_le_right one (mul e t))
  have h2 : eqv (sumQ (es.map (fun e => mul e t))) (mul (sumQ es) t) :=
    sumQ_map_mul_right t es
  have h3 : le (mul (sumQ es) t) (mul (ofNat m) t) :=
    mul_le_mul_of_nonneg_right ht0 hbudget
  exact le_trans (le_of_eqv_right h1 h2) h3

/-- `FD2a` complementary mass non-negativity: `m * t - ∑ F_0^(i)(t) ≥ 0`. -/
theorem fd2a_complementary_mass_nonneg (es : List RatQ) (m : Nat) (t : RatQ)
    (ht0 : le zero t) (hbudget : le (sumQ es) (ofNat m)) :
    le zero (sub (mul (ofNat m) t) (sumQ (es.map (fun e => nullCdfFromE e t)))) :=
  (sub_nonneg_iff _ _).mpr (fd2a_compound_e_cdf_sum_le_mt es m t ht0 hbudget)

/-- `FD2b` (`Eq. 4`): Support-Line (`SL`) maximal argmin `r` certifies strict discrete slope
    `(P_(j) - P_(r)) * m > α * (j - r)` for every `j > r` (iff formulation). -/
theorem fd2b_sl_slope_optimality (pr pj alpha : RatQ) (r j m : Nat) (hrj : r < j) :
    lt (slObjective pr alpha r m) (slObjective pj alpha j m) ↔
    lt (mul alpha (ofNat (j - r))) (mul (ofNat m) (sub pj pr)) := by
  have haddNat : r + (j - r) = j := Nat.add_sub_of_le (Nat.le_of_lt hrj)
  have hofNat : eqv (ofNat j) (add (ofNat r) (ofNat (j - r))) := by
    have h := ofNat_add r (j - r)
    rw [haddNat] at h
    exact h
  have hdiff : eqv (sub (slObjective pj alpha j m) (slObjective pr alpha r m))
                   (sub (mul (ofNat m) (sub pj pr)) (mul alpha (ofNat (j - r)))) := by
    unfold slObjective
    have h1 := sub_add_rearr (mul (ofNat m) pj) (mul (ofNat m) pr)
                             (neg (mul alpha (ofNat j))) (neg (mul alpha (ofNat r)))
    have hre1 : eqv (sub (mul (ofNat m) pj) (mul (ofNat m) pr)) (mul (ofNat m) (sub pj pr)) :=
      (mul_sub_left (ofNat m) pj pr).symm
    have hre2 : eqv (sub (neg (mul alpha (ofNat j))) (neg (mul alpha (ofNat r))))
                    (neg (mul alpha (ofNat (j - r)))) := by
      have ha : eqv (mul alpha (ofNat j)) (add (mul alpha (ofNat r)) (mul alpha (ofNat (j - r)))) :=
        eqv_trans (mul_eqv_mul (eqv_refl alpha) hofNat) (mul_add_left alpha (ofNat r) (ofNat (j - r)))
      have hb : eqv (sub (mul alpha (ofNat j)) (mul alpha (ofNat r))) (mul alpha (ofNat (j - r))) := by
        have hs := sub_eqv_sub ha (eqv_refl (mul alpha (ofNat r)))
        have hc := add_sub_cancel (mul alpha (ofNat (j - r))) (mul alpha (ofNat r))
        have hcomm := sub_eqv_sub (add_comm (mul alpha (ofNat r)) (mul alpha (ofNat (j - r))))
                                  (eqv_refl (mul alpha (ofNat r)))
        exact eqv_trans hs (eqv_trans hcomm hc)
      have hneg_sub : ∀ x y : RatQ, eqv (sub (neg x) (neg y)) (neg (sub x y)) := fun x y => by
        simp only [eqv, sub, add, neg, Int.neg_mul, Int.neg_add, Int.neg_neg]
      have hns := hneg_sub (mul alpha (ofNat j)) (mul alpha (ofNat r))
      have hnb : eqv (neg (sub (mul alpha (ofNat j)) (mul alpha (ofNat r))))
                     (neg (mul alpha (ofNat (j - r)))) := by
        unfold eqv at hb ⊢; simp only [neg, Int.neg_mul]; exact congrArg Neg.neg hb
      exact eqv_trans hns hnb
    exact eqv_trans h1 (add_eqv_add hre1 hre2)
  constructor
  · intro hlt
    have hpos : lt zero (sub (slObjective pj alpha j m) (slObjective pr alpha r m)) :=
      (sub_pos_iff _ _).mpr hlt
    exact (sub_pos_iff _ _).mp (lt_of_eqv_right hpos hdiff)
  · intro hlt
    have hpos : lt zero (sub (mul (ofNat m) (sub pj pr)) (mul alpha (ofNat (j - r)))) :=
      (sub_pos_iff _ _).mpr hlt
    exact (sub_pos_iff _ _).mp (lt_of_eqv_right hpos hdiff.symm)

/-- `FD2b` (`Thm. 3.4`): exact subset-peeling condition
    `b (1 - γ)(1 - γ_0) < γ_0 - γ` strictly tightens `b α + α/(1 - γ) < α/(1 - γ_0)`. -/
theorem fd2b_subset_peeling_tightens (alpha gamma gamma0 : RatQ) (b : Nat)
    (hα0 : lt zero alpha) (hg1 : lt gamma one) (hg01 : lt gamma0 one)
    (hpeel : lt (mul (ofNat b) (mul (sub one gamma) (sub one gamma0))) (sub gamma0 gamma)) :
    lt (peeledBFDR alpha gamma b hg1) (unpeeledBFDR alpha gamma0 hg01) := by
  let d := sub one gamma
  let d0 := sub one gamma0
  have hd : lt zero d := (sub_pos_iff one gamma).mpr hg1
  have hd0 : lt zero d0 := (sub_pos_iff one gamma0).mpr hg01
  have hdd0 : lt zero (mul d d0) := mul_pos hd hd0
  -- Multiply both sides by positive d * d0
  have hlhs_mul : eqv (mul (peeledBFDR alpha gamma b hg1) (mul d d0))
                      (add (mul (mul (ofNat b) alpha) (mul d d0)) (mul alpha d0)) := by
    unfold peeledBFDR
    have e1 := add_mul_right (mul (ofNat b) alpha) (divPos alpha d hd) (mul d d0)
    have e2 : eqv (mul (divPos alpha d hd) (mul d d0)) (mul alpha d0) :=
      eqv_trans (mul_assoc (divPos alpha d hd) d d0).symm
                (mul_eqv_mul (mul_divPos_cancel alpha d hd) (eqv_refl d0))
    exact eqv_trans e1 (add_eqv_add (eqv_refl _) e2)
  have hrhs_mul : eqv (mul (unpeeledBFDR alpha gamma0 hg01) (mul d d0)) (mul alpha d) := by
    unfold unpeeledBFDR
    have e1 := mul_eqv_mul (eqv_refl (divPos alpha d0 hd0)) (mul_comm d d0)
    have e2 := (mul_assoc (divPos alpha d0 hd0) d0 d).symm
    have e3 := mul_eqv_mul (mul_divPos_cancel alpha d0 hd0) (eqv_refl d)
    exact eqv_trans e1 (eqv_trans e2 e3)
  have hgap : eqv (sub d d0) (sub gamma0 gamma) := by
    have h1 := sub_add_rearr one one (neg gamma) (neg gamma0)
    have h2 : eqv (sub one one) zero := sub_self_eqv_zero one
    have h3 : eqv (sub (neg gamma) (neg gamma0)) (sub gamma0 gamma) := by
      simp only [eqv, sub, add, neg, Int.neg_mul, Int.neg_neg]
      rw [Int.add_comm (-(gamma.num * gamma0.den)), Int.mul_comm gamma.den gamma0.den]
    exact eqv_trans h1 (eqv_trans (add_eqv_add h2 h3) (zero_add _))
  have hscaled : lt (mul (mul (ofNat b) alpha) (mul d d0)) (mul alpha (sub d d0)) := by
    have hm := mul_lt_mul_of_pos_left hα0 hpeel
    have el : eqv (mul alpha (mul (ofNat b) (mul d d0))) (mul (mul (ofNat b) alpha) (mul d d0)) :=
      eqv_trans (mul_assoc alpha (ofNat b) (mul d d0)).symm
                (mul_eqv_mul (mul_comm alpha (ofNat b)) (eqv_refl _))
    have er : eqv (mul alpha (sub gamma0 gamma)) (mul alpha (sub d d0)) :=
      mul_eqv_mul (eqv_refl alpha) hgap.symm
    exact lt_of_eqv_left el.symm (lt_of_eqv_right hm er)
  have hadd : lt (add (mul (mul (ofNat b) alpha) (mul d d0)) (mul alpha d0))
                 (add (mul alpha (sub d d0)) (mul alpha d0)) :=
    add_lt_add_of_lt_of_le hscaled (le_refl (mul alpha d0))
  have hr_simp : eqv (add (mul alpha (sub d d0)) (mul alpha d0)) (mul alpha d) :=
    eqv_trans (add_eqv_add (mul_sub_left alpha d d0) (eqv_refl _)) (sub_add_cancel (mul alpha d) (mul alpha d0))
  have hlt_prod : lt (mul (peeledBFDR alpha gamma b hg1) (mul d d0))
                     (mul (unpeeledBFDR alpha gamma0 hg01) (mul d d0)) :=
    lt_of_eqv_left hlhs_mul (lt_of_eqv_right (lt_of_eqv_right hadd hr_simp) hrhs_mul.symm)
  exact lt_of_mul_lt_mul_right_pos hdd0 hlt_prod

/-- `FD2b` (`Prop. 3.3`): finite-sample inflation `1 - (1 - α)^k > α` for all `α ∈ (0, 1)`
    and `k ≥ 2`. -/
theorem fd2b_prop33_finite_sample_inflation (alpha : RatQ) (k : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hk : 2 ≤ k) :
    lt alpha (prop33Inflation alpha k) := by
  let q := sub one alpha
  have hq0 : lt zero q := (sub_pos_iff one alpha).mpr hα1
  have hq1 : lt q one := by
    have hsub : lt (sub one alpha) (sub one zero) :=
      add_lt_add_of_le_of_lt (le_refl one) (neg_lt_neg hα0)
    exact lt_of_eqv_right hsub (sub_zero one)
  have hpow_le : le (powQ q k) (powQ q 2) :=
    powQ_antitone_of_le_one (le_of_lt hq0) (le_of_lt hq1) hk
  have hsq_lt : lt (powQ q 2) q := by
    have h1 : eqv (powQ q 2) (mul q q) := by
      unfold powQ
      exact mul_eqv_mul (eqv_refl q) (mul_one q)
    have h2 : lt (mul q q) (mul one q) := mul_lt_mul_of_pos_right hq0 hq1
    exact lt_of_eqv_left h1 (lt_of_eqv_right h2 (one_mul q))
  have hpow_lt : lt (powQ q k) q := lt_of_le_of_lt hpow_le hsq_lt
  -- 1 - q = alpha, so q > powQ q k => alpha = 1 - q < 1 - powQ q k
  have h1mq : eqv (sub one q) alpha := by
    simp only [q, eqv, sub, add, neg, one, ofInt, Int.mul_one, Int.one_mul, Int.neg_add, Int.neg_neg]
    rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  have hlt_sub : lt (sub one q) (sub one (powQ q k)) :=
    add_lt_add_of_le_of_lt (le_refl one) (neg_lt_neg hpow_lt)
  exact lt_of_eqv_left h1mq.symm hlt_sub

/-- Constructive refutation of `BUG2a`: over-budgeted compound `e`-weights `[3/2, 3/2]` (`m = 2`)
    at `t = 1/2` produce null CDF sum `3/2 > 1 = m * t`. -/
theorem bug2a_overbudget_compound_e_witness :
    lt (mul (ofNat 2) half)
       (sumQ ([mkPos 3 2 (by decide), mkPos 3 2 (by decide)].map (fun e => nullCdfFromE e half))) := by
  decide

/-- Constructive refutation of `BUG2b`: `Prop. 3.3` finite-sample inflation at `α = 1/10, k = 2`
    yields `1 - (9/10)^2 = 19/100 > 1/10 = α`. -/
theorem bug2b_prop33_inflation_witness :
    lt tenth (prop33Inflation tenth 2) := by
  decide

end FD2
end FDRCert
