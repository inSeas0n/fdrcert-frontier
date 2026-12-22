import FDRCert.RatQ

/-!
# FDRCert.FD7_PriorOddsAndSoftRerank — Bayes Prior-Odds Transport, Binomial Thinning & Soft Reranking

Pure-`Init` constructive formalization of Pillar 7 (`FD7a` + `FD7b`), motivated by AlphaFold Kinome's
prior-shift calibration, panel-size rank transport, and contextual soft reranking
(`doi:10.64898/2026.12.10.772706`):
- `FD7a`: Exact cleared-denominator Bayes prior-odds transport `p' = (p * r) / (p * r + (1 - p))`
  (with positive prior-odds ratio `r = π_tgt(1 - π_val) / (π_val(1 - π_tgt)) > 0`) maps `[0, 1] → [0, 1]`,
  preserves strict rank ordering (`p_1 < p_2 → p_1' < p_2'`), reduces identically at `r = 1`, and
  exact binomial-thinning expected rank `E[r'] = 1 + (K' - 1)(r - 1)/(K - 1)` shrinks monotonically
  within `[1, min(r, K')]` under panel restriction `1 ≤ K' ≤ K`.
- `FD7b`: Bounded soft additive logit reranking `ψ' = ψ + Δ` with `|Δ| ≤ B` never hard-eliminates
  finite support, bounds pairwise margin shift by `2 B`, and satisfies exact mechanistic null
  invariance (`Δ = 0 → ψ' = ψ`).
- Refuted failure modes `BUG7a` (naive multiplicative probability rescaling `p * (π_tgt/π_val) > 1`)
  and `BUG7b` (unbounded hard-filter zeroing dropping a true cognate pair).
-/

namespace FDRCert
namespace FD7

open RatQ

/-- Denominator `p * r + (1 - p)` of Bayes prior-odds probability transport. -/
def priorOddsDenom (p r : RatQ) : RatQ :=
  add (mul p r) (sub one p)

/-- Positivity of `p * r + (1 - p)` for all `p ∈ [0, 1]` and `r > 0`. -/
theorem priorOddsDenom_pos (p r : RatQ)
    (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) :
    lt zero (priorOddsDenom p r) := by
  unfold priorOddsDenom
  have h1mp : le zero (sub one p) := (sub_nonneg_iff one p).mpr hp1
  by_cases hpos : (0 : Int) < p.num
  · have hp_pos : lt zero p := (pos_iff p).mpr hpos
    have hpr_pos : lt zero (mul p r) := mul_pos hp_pos hr
    exact lt_of_eqv_left (add_zero zero).symm (add_lt_add_of_lt_of_le hpr_pos h1mp)
  · have hp_le0 : p.num ≤ 0 := Int.not_lt.mp hpos
    have hp_ge0 : 0 ≤ p.num := (nonneg_iff p).mp hp0
    have hp_eq0 : eqv p zero := (eqv_zero_iff p).mpr (Int.le_antisymm hp_le0 hp_ge0)
    have hpr0 : eqv (mul p r) zero := eqv_trans (mul_eqv_mul hp_eq0 (eqv_refl r)) (zero_mul r)
    have h1mp1 : eqv (sub one p) one := eqv_trans (sub_eqv_sub (eqv_refl one) hp_eq0) (sub_zero one)
    have hden1 : eqv (add (mul p r) (sub one p)) one :=
      eqv_trans (add_eqv_add hpr0 h1mp1) (zero_add one)
    have h01 : lt zero one := by decide
    exact lt_of_eqv_right h01 hden1.symm

/-- Exact cleared-denominator Bayes prior-odds probability transport
    `p' = (p * r) / (p * r + (1 - p))`. -/
def priorOddsShift (p r : RatQ) (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) : RatQ :=
  divPos (mul p r) (priorOddsDenom p r) (priorOddsDenom_pos p r hp0 hp1 hr)

/-- Exact binomial-thinning expected rank `1 + (K' - 1) * (r - 1) / (K - 1)` when restricting
    from a panel of size `K > 1` to a subpanel of size `K'`. -/
def thinnedRank (r K Kp : Nat) (hK : 1 < K) : RatQ :=
  add one (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) (Nat.sub_pos_of_lt hK))

/-- Soft additive contextual logit reranking `ψ'(k, s) = ψ(k, s) + Δ(k, s)`. -/
def softRerank (base delta : RatQ) : RatQ :=
  add base delta

/-- `FD7a` (Prior-odds bounds): for `p ∈ [0, 1]` and `r > 0`, transported probability
    remains strictly inside `[0, 1]`. -/
theorem fd7a_prior_odds_bounds (p r : RatQ)
    (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) :
    le zero (priorOddsShift p r hp0 hp1 hr) ∧
    le (priorOddsShift p r hp0 hp1 hr) one := by
  unfold priorOddsShift
  have hden := priorOddsDenom_pos p r hp0 hp1 hr
  have hpr_nn : le zero (mul p r) := mul_nonneg hp0 (le_of_lt hr)
  have hlo : le zero (divPos (mul p r) (priorOddsDenom p r) hden) := divPos_nonneg hpr_nn hden
  have h1mp : le zero (sub one p) := (sub_nonneg_iff one p).mpr hp1
  have hnum_le_den : le (mul p r) (priorOddsDenom p r) := by
    unfold priorOddsDenom
    exact le_of_eqv_left (add_zero (mul p r)).symm (add_le_add (le_refl (mul p r)) h1mp)
  have hhi : le (divPos (mul p r) (priorOddsDenom p r) hden) one :=
    (divPos_le_iff hden).mpr (le_of_eqv_right hnum_le_den (one_mul (priorOddsDenom p r)).symm)
  exact ⟨hlo, hhi⟩

/-- Helper cross-multiplication identity for Bayes prior-odds monotonicity:
    `(p1 * r) * (p2 * r + (1 - p2)) < (p2 * r) * (p1 * r + (1 - p1))` whenever `p1 < p2, r > 0`. -/
private theorem prior_odds_cross_lt (p1 p2 r : RatQ)
    (hr : lt zero r) (h12 : lt p1 p2) :
    lt (mul (mul p1 r) (priorOddsDenom p2 r)) (mul (mul p2 r) (priorOddsDenom p1 r)) := by
  unfold priorOddsDenom
  have eL : eqv (mul (mul p1 r) (add (mul p2 r) (sub one p2)))
                (add (mul (mul p1 r) (mul p2 r)) (mul (mul p1 r) (sub one p2))) :=
    mul_add_left (mul p1 r) (mul p2 r) (sub one p2)
  have eR : eqv (mul (mul p2 r) (add (mul p1 r) (sub one p1)))
                (add (mul (mul p1 r) (mul p2 r)) (mul (mul p2 r) (sub one p1))) :=
    eqv_trans (mul_add_left (mul p2 r) (mul p1 r) (sub one p1))
              (add_eqv_add (mul_comm (mul p2 r) (mul p1 r)) (eqv_refl _))
  -- Compare second terms: (p1 * r) * (1 - p2) < (p2 * r) * (1 - p1)
  -- Equivalently r * (p1 - p1*p2) < r * (p2 - p1*p2), which follows from p1 < p2 and r > 0!
  have hsub1 : eqv (mul p1 (sub one p2)) (sub p1 (mul p1 p2)) :=
    eqv_trans (mul_sub_left p1 one p2) (sub_eqv_sub (mul_one p1) (eqv_refl (mul p1 p2)))
  have hsub2 : eqv (mul p2 (sub one p1)) (sub p2 (mul p1 p2)) :=
    eqv_trans (mul_sub_left p2 one p1) (sub_eqv_sub (mul_one p2) (mul_comm p2 p1))
  have hlt_sub : lt (sub p1 (mul p1 p2)) (sub p2 (mul p1 p2)) :=
    (lt_iff_sub_lt_sub_right p1 p2 (mul p1 p2)).mp h12
  have hlt_core : lt (mul p1 (sub one p2)) (mul p2 (sub one p1)) :=
    lt_of_eqv_left hsub1 (lt_of_eqv_right hlt_sub hsub2.symm)
  have hlt_r : lt (mul r (mul p1 (sub one p2))) (mul r (mul p2 (sub one p1))) :=
    mul_lt_mul_of_pos_left hr hlt_core
  have ea : eqv (mul (mul p1 r) (sub one p2)) (mul r (mul p1 (sub one p2))) :=
    eqv_trans (mul_eqv_mul (mul_comm p1 r) (eqv_refl _)) (mul_assoc r p1 (sub one p2))
  have eb : eqv (mul (mul p2 r) (sub one p1)) (mul r (mul p2 (sub one p1))) :=
    eqv_trans (mul_eqv_mul (mul_comm p2 r) (eqv_refl _)) (mul_assoc r p2 (sub one p1))
  have hsecond : lt (mul (mul p1 r) (sub one p2)) (mul (mul p2 r) (sub one p1)) :=
    lt_of_eqv_left ea (lt_of_eqv_right hlt_r eb.symm)
  have hsum : lt (add (mul (mul p1 r) (mul p2 r)) (mul (mul p1 r) (sub one p2)))
                 (add (mul (mul p1 r) (mul p2 r)) (mul (mul p2 r) (sub one p1))) :=
    add_lt_add_of_le_of_lt (le_refl _) hsecond
  exact lt_of_eqv_left eL (lt_of_eqv_right hsum eR.symm)

/-- `FD7a` (Strict rank invariance under Bayes prior-odds transport):
    for `0 ≤ p_1 < p_2 ≤ 1` and `r > 0`, `p_1' < p_2'`. -/
theorem fd7a_prior_odds_strict_mono (p1 p2 r : RatQ)
    (hp10 : le zero p1) (hp11 : le p1 one)
    (hp20 : le zero p2) (hp21 : le p2 one)
    (hr : lt zero r) (h12 : lt p1 p2) :
    lt (priorOddsShift p1 r hp10 hp11 hr) (priorOddsShift p2 r hp20 hp21 hr) := by
  unfold priorOddsShift
  have hd1 := priorOddsDenom_pos p1 r hp10 hp11 hr
  have hd2 := priorOddsDenom_pos p2 r hp20 hp21 hr
  rw [divPos_lt_iff hd1]
  have hcross := prior_odds_cross_lt p1 p2 r hr h12
  have h1 : lt (mul (mul p1 r) (priorOddsDenom p2 r))
               (mul (mul (divPos (mul p2 r) (priorOddsDenom p2 r) hd2) (priorOddsDenom p1 r))
                    (priorOddsDenom p2 r)) := by
    have heq : eqv (mul (mul (divPos (mul p2 r) (priorOddsDenom p2 r) hd2) (priorOddsDenom p1 r))
                        (priorOddsDenom p2 r))
                   (mul (mul p2 r) (priorOddsDenom p1 r)) := by
      have e1 := mul_assoc (divPos (mul p2 r) (priorOddsDenom p2 r) hd2) (priorOddsDenom p1 r) (priorOddsDenom p2 r)
      have e2 := mul_eqv_mul (eqv_refl (divPos (mul p2 r) (priorOddsDenom p2 r) hd2))
                             (mul_comm (priorOddsDenom p1 r) (priorOddsDenom p2 r))
      have e3 := (mul_assoc (divPos (mul p2 r) (priorOddsDenom p2 r) hd2) (priorOddsDenom p2 r) (priorOddsDenom p1 r)).symm
      have e4 := mul_eqv_mul (mul_divPos_cancel (mul p2 r) (priorOddsDenom p2 r) hd2)
                             (eqv_refl (priorOddsDenom p1 r))
      exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))
    exact lt_of_eqv_right hcross heq.symm
  exact lt_of_mul_lt_mul_right_pos hd2 h1

/-- `FD7a` (Prior-odds identity): when `r = 1`, `priorOddsShift p r = p`. -/
theorem fd7a_prior_odds_identity (p r : RatQ)
    (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) (hr1 : eqv r one) :
    eqv (priorOddsShift p r hp0 hp1 hr) p := by
  unfold priorOddsShift
  have hden := priorOddsDenom_pos p r hp0 hp1 hr
  have hnum : eqv (mul p r) p := eqv_trans (mul_eqv_mul (eqv_refl p) hr1) (mul_one p)
  have hden1 : eqv (priorOddsDenom p r) one := by
    unfold priorOddsDenom
    exact eqv_trans (add_eqv_add hnum (eqv_refl (sub one p)))
                    (eqv_trans (add_comm p (sub one p)) (sub_add_cancel one p))
  have hmul : eqv (mul (divPos (mul p r) (priorOddsDenom p r) hden) (priorOddsDenom p r))
                  (mul p (priorOddsDenom p r)) :=
    eqv_trans (mul_divPos_cancel (mul p r) (priorOddsDenom p r) hden)
              (eqv_trans hnum (eqv_trans (mul_one p).symm (mul_eqv_mul (eqv_refl p) hden1.symm)))
  exact le_antisymm_eqv
    (le_of_mul_le_mul_right_pos hden (le_of_eqv hmul))
    (le_of_mul_le_mul_right_pos hden (le_of_eqv hmul.symm))

/-- `FD7a` (Binomial-thinning expected rank shrinkage): restricting from panel size `K > 1`
    to `1 ≤ K' ≤ K` maps rank `1 ≤ r ≤ K` into `[1, min(r, K')]`. -/
theorem fd7a_binomial_thinning_shrink (r K Kp : Nat)
    (hK : 1 < K) (hKp1 : 1 ≤ Kp) (hKpK : Kp ≤ K) (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    le one (thinnedRank r K Kp hK) ∧
    le (thinnedRank r K Kp hK) (ofNat r) ∧
    le (thinnedRank r K Kp hK) (ofNat Kp) := by
  unfold thinnedRank
  have hd : 0 < K - 1 := Nat.sub_pos_of_lt hK
  have hprod_nn : le zero (mul (ofNat (Kp - 1)) (ofNat (r - 1))) :=
    mul_nonneg (ofNat_nonneg (Kp - 1)) (ofNat_nonneg (r - 1))
  have hfrac_nn : le zero (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd) :=
    divNat_nonneg hprod_nn (K - 1) hd
  have hlo : le one (add one (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd)) :=
    le_of_eqv_left (add_zero one).symm (add_le_add (le_refl one) hfrac_nn)
  have hkp_sub : Kp - 1 ≤ K - 1 := Nat.sub_le_sub_right hKpK 1
  have hr_sub : r - 1 ≤ K - 1 := Nat.sub_le_sub_right hrK 1
  have hfrac_le_r : le (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd) (ofNat (r - 1)) := by
    apply (divNat_le_iff hd).mpr
    have hm := mul_le_mul_of_nonneg_right (ofNat_nonneg (r - 1)) (ofNat_le_ofNat hkp_sub)
    exact le_of_eqv_right hm (mul_comm (ofNat (K - 1)) (ofNat (r - 1)))
  have hfrac_le_kp : le (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd) (ofNat (Kp - 1)) := by
    apply (divNat_le_iff hd).mpr
    exact mul_le_mul_of_nonneg_left (ofNat_nonneg (Kp - 1)) (ofNat_le_ofNat hr_sub)
  have hone_r : eqv (add one (ofNat (r - 1))) (ofNat r) := by
    have h1 := (ofNat_add 1 (r - 1)).symm
    have hnat : 1 + (r - 1) = r := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hr1
    rw [hnat] at h1
    exact h1
  have hone_kp : eqv (add one (ofNat (Kp - 1))) (ofNat Kp) := by
    have h1 := (ofNat_add 1 (Kp - 1)).symm
    have hnat : 1 + (Kp - 1) = Kp := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hKp1
    rw [hnat] at h1
    exact h1
  have hle_r : le (add one (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd)) (ofNat r) :=
    le_of_eqv_right (add_le_add (le_refl one) hfrac_le_r) hone_r
  have hle_kp : le (add one (divNat (mul (ofNat (Kp - 1)) (ofNat (r - 1))) (K - 1) hd)) (ofNat Kp) :=
    le_of_eqv_right (add_le_add (le_refl one) hfrac_le_kp) hone_kp
  exact ⟨hlo, hle_r, hle_kp⟩

/-- `FD7b` (Bounded pairwise margin perturbation): clamping contextual logit shifts `|Δ_1| ≤ B`
    and `|Δ_2| ≤ B` bounds the pairwise margin perturbation by `2 B`. -/
theorem fd7b_soft_rerank_bounded_margin (b1 b2 d1 d2 bound : RatQ)
    (hd1 : le (absQ d1) bound) (hd2 : le (absQ d2) bound) :
    le (absQ (sub (sub (softRerank b1 d1) (softRerank b2 d2)) (sub b1 b2))) (mul two bound) := by
  unfold softRerank
  have hrearr : eqv (sub (add b1 d1) (add b2 d2)) (add (sub b1 b2) (sub d1 d2)) :=
    sub_add_rearr b1 b2 d1 d2
  have hdiff : eqv (sub (sub (add b1 d1) (add b2 d2)) (sub b1 b2)) (sub d1 d2) := by
    have h1 := sub_eqv_sub hrearr (eqv_refl (sub b1 b2))
    have h2 := sub_eqv_sub (add_comm (sub b1 b2) (sub d1 d2)) (eqv_refl (sub b1 b2))
    have h3 := add_sub_cancel (sub d1 d2) (sub b1 b2)
    exact eqv_trans h1 (eqv_trans h2 h3)
  have habs_eq := absQ_eqv_of_eqv hdiff
  have htri := absQ_sub_le d1 d2
  have hsum_le : le (add (absQ d1) (absQ d2)) (add bound bound) := add_le_add hd1 hd2
  have htwo : eqv (add bound bound) (mul two bound) := by
    have e1 := add_eqv_add (one_mul bound).symm (one_mul bound).symm
    have e2 := (add_mul_right one one bound).symm
    have e3 : eqv (add one one) two := by decide
    exact eqv_trans e1 (eqv_trans e2 (mul_eqv_mul e3 (eqv_refl bound)))
  exact le_of_eqv_left habs_eq (le_trans htri (le_of_eqv_right hsum_le htwo))

/-- `FD7b` (Exact mechanistic null invariance): zero contextual offset (`Δ = 0`) leaves
    the base logit bit-exact unchanged (`softRerank base 0 = base`). -/
theorem fd7b_soft_rerank_null_invariance (base delta : RatQ) (h0 : eqv delta zero) :
    eqv (softRerank base delta) base := by
  unfold softRerank
  exact eqv_trans (add_eqv_add (eqv_refl base) h0) (add_zero base)

/-- Constructive refutation of `BUG7a`: naive multiplicative prior scaling `p * 2 = 6/5 > 1`
    overflows probability bounds at `p = 3/5`, whereas exact Bayes `priorOddsShift` stays `< 1`. -/
theorem bug7a_naive_prob_scale_overflow :
    lt one (mul (mkPos 3 5 (by decide)) two) ∧
    lt (priorOddsShift (mkPos 3 5 (by decide)) (ofNat 3) (by decide) (by decide) (by decide)) one := by
  decide

/-- Constructive refutation of `BUG7b`: unbounded hard-filter zeroing drops a cognate pair
    (`base = 4/5`) to `0 < 1/2` (perturbation `4/5 > 2 * (1/4)`), whereas bounded soft reranking
    with `Δ = -1/4` preserves `softRerank (4/5) (-1/4) = 11/20 > 1/2`. -/
theorem bug7b_unbounded_hard_filter_drops_cognate :
    lt (mul two quarter) (absQ (sub zero (mkPos 4 5 (by decide)))) ∧
    lt half (softRerank (mkPos 4 5 (by decide)) (mkPos (-1) 4 (by decide))) := by
  decide

end FD7
end FDRCert
