import FDRCert.RatQ

/-!
# FDRCert.FD8_BenjaminiBogomolovFDR — 2-Stage Benjamini–Bogomolov Hierarchical Selective FDR

Pure-`Init` constructive formalization of Pillar 8 (`FD8a` + `FD8b`), formalizing the 2-stage
Benjamini–Bogomolov selective inference level adjustment used in hierarchical family screening
(e.g., AlphaFold Kinome's blind homology-deduplicated family discovery,
`doi:10.64898/2026.12.10.772706`):
- `FD8a`: Stage-2 adjusted family level `q_eff = q * R_sel / M` satisfies `0 < q_eff ≤ q < 1`
  for `0 < q < 1` and `1 ≤ R_sel ≤ M`, strictly tightens whenever `R_sel < M`, and reduces
  identically to standard BH (`q_eff = q`) when all `M` families are selected (`R_sel = M`).
- `FD8b`: Averaging per-family Stage-2 errors bounded by `q_eff` across `|S| ≤ R_sel` selected
  families controls selective FDR by `(|S| / M) * q ≤ q`; within-family BH step-up thresholds
  `k * q_eff / m_g` are strictly increasing in rank `k` and non-decreasing in `R_sel`.
- Refuted failure modes `BUG8a` (omitting the `R_sel / M` factor inflates Stage-2 selective FDR
  by `M / R_sel`) and `BUG8b` (overselecting `R_sel > M` breaches the target FDR `q`).
-/

namespace FDRCert
namespace FD8

open RatQ

/-- 2-stage Benjamini–Bogomolov Stage-2 adjusted FDR level `q_eff = q * R_sel / M`. -/
def bbStage2Level (q : RatQ) (rSel mFam : Nat) (hm : 0 < mFam) : RatQ :=
  divNat (mul q (ofNat rSel)) mFam hm

/-- Within-family Benjamini–Hochberg step-up threshold `k * q_eff / m_g`. -/
def bbStepupThresh (q : RatQ) (rSel mFam k mG : Nat) (hm : 0 < mFam) (hmg : 0 < mG) : RatQ :=
  divNat (mul (ofNat k) (bbStage2Level q rSel mFam hm)) mG hmg

/-- `FD8a` (Stage-2 level bounds): for `0 < q < 1` and `1 ≤ R_sel ≤ M`,
    `0 < q_eff ≤ q < 1`. -/
theorem fd8a_bb_level_bounds (q : RatQ) (rSel mFam : Nat)
    (hq0 : lt zero q) (hq1 : lt q one)
    (hr1 : 1 ≤ rSel) (hrm : rSel ≤ mFam) (hm : 0 < mFam) :
    lt zero (bbStage2Level q rSel mFam hm) ∧
    le (bbStage2Level q rSel mFam hm) q ∧
    lt (bbStage2Level q rSel mFam hm) one := by
  unfold bbStage2Level
  have hrpos : lt zero (ofNat rSel) := ofNat_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hr1)
  have hpos : lt zero (divNat (mul q (ofNat rSel)) mFam hm) :=
    divNat_pos (mul_pos hq0 hrpos) mFam hm
  have hle_q : le (divNat (mul q (ofNat rSel)) mFam hm) q :=
    (divNat_le_iff hm).mpr (mul_le_mul_of_nonneg_left (le_of_lt hq0) (ofNat_le_ofNat hrm))
  have hlt1 : lt (divNat (mul q (ofNat rSel)) mFam hm) one := lt_of_le_of_lt hle_q hq1
  exact ⟨hpos, hle_q, hlt1⟩

/-- `FD8a` (Strict shrinkage under selective screening): whenever `q > 0` and `R_sel < M`,
    `q_eff < q` strictly. -/
theorem fd8a_bb_strict_shrinkage (q : RatQ) (rSel mFam : Nat)
    (hq0 : lt zero q) (hrm : rSel < mFam) (hm : 0 < mFam) :
    lt (bbStage2Level q rSel mFam hm) q := by
  unfold bbStage2Level
  exact (divNat_lt_iff hm).mpr (mul_lt_mul_of_pos_left hq0 (ofNat_lt_ofNat hrm))

/-- `FD8a` (Standard BH reduction): when all `M` families are selected (`R_sel = M`),
    `q_eff = q` identically. -/
theorem fd8a_bb_bh_reduction (q : RatQ) (mFam : Nat) (hm : 0 < mFam) :
    eqv (bbStage2Level q mFam mFam hm) q := by
  unfold bbStage2Level
  have h := mul_divNat_cancel (mul q (ofNat mFam)) mFam hm
  have hm_pos : lt zero (ofNat mFam) := ofNat_pos hm
  exact le_antisymm_eqv
    (le_of_mul_le_mul_right_pos hm_pos (le_of_eqv h))
    (le_of_mul_le_mul_right_pos hm_pos (le_of_eqv h.symm))

/-- `FD8b` (Selective hierarchical FDR control): if `|S| ≤ R_sel ≤ M` selected families each
    satisfy within-family error `f_g ≤ q_eff = q * R_sel / M`, then the selective average error
    satisfies `(1 / R_sel) * ∑_{g ∈ S} f_g ≤ (|S| / M) * q ≤ q`. -/
theorem fd8b_bb_selective_fdr_bound (q : RatQ) (rSel mFam : Nat) (famErrs : List RatQ)
    (hq0 : le zero q) (hr : 0 < rSel) (hrm : rSel ≤ mFam) (hm : 0 < mFam)
    (hlen : famErrs.length ≤ rSel)
    (heach : ∀ f ∈ famErrs, le f (bbStage2Level q rSel mFam hm)) :
    le (divNat (sumQ famErrs) rSel hr) (divNat (mul (ofNat famErrs.length) q) mFam hm) ∧
    le (divNat (sumQ famErrs) rSel hr) q := by
  have hsum : le (sumQ famErrs) (mul (ofNat famErrs.length) (bbStage2Level q rSel mFam hm)) :=
    sumQ_const_le famErrs (bbStage2Level q rSel mFam hm) heach
  have hbound1 : le (divNat (sumQ famErrs) rSel hr)
                    (divNat (mul (ofNat famErrs.length) q) mFam hm) := by
    apply (divNat_le_iff hr).mpr
    -- Need: sumQ famErrs ≤ divNat (|S| * q) mFam * rSel
    -- Show: |S| * bbStage2Level q rSel mFam ≈ divNat (|S| * q) mFam * rSel
    have heq : eqv (mul (ofNat famErrs.length) (bbStage2Level q rSel mFam hm))
                   (mul (divNat (mul (ofNat famErrs.length) q) mFam hm) (ofNat rSel)) := by
      have hm_pos : lt zero (ofNat mFam) := ofNat_pos hm
      have hL : eqv (mul (mul (ofNat famErrs.length) (bbStage2Level q rSel mFam hm)) (ofNat mFam))
                    (mul (mul (ofNat famErrs.length) q) (ofNat rSel)) := by
        have e1 := mul_assoc (ofNat famErrs.length) (bbStage2Level q rSel mFam hm) (ofNat mFam)
        have e2 := mul_eqv_mul (eqv_refl (ofNat famErrs.length))
                               (mul_divNat_cancel (mul q (ofNat rSel)) mFam hm)
        have e3 := (mul_assoc (ofNat famErrs.length) q (ofNat rSel)).symm
        exact eqv_trans e1 (eqv_trans e2 e3)
      have hR : eqv (mul (mul (divNat (mul (ofNat famErrs.length) q) mFam hm) (ofNat rSel)) (ofNat mFam))
                    (mul (mul (ofNat famErrs.length) q) (ofNat rSel)) := by
        have e1 := mul_assoc (divNat (mul (ofNat famErrs.length) q) mFam hm) (ofNat rSel) (ofNat mFam)
        have e2 := mul_eqv_mul (eqv_refl (divNat (mul (ofNat famErrs.length) q) mFam hm))
                               (mul_comm (ofNat rSel) (ofNat mFam))
        have e3 := (mul_assoc (divNat (mul (ofNat famErrs.length) q) mFam hm) (ofNat mFam) (ofNat rSel)).symm
        have e4 := mul_eqv_mul (mul_divNat_cancel (mul (ofNat famErrs.length) q) mFam hm) (eqv_refl (ofNat rSel))
        exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))
      have hboth := eqv_trans hL hR.symm
      exact le_antisymm_eqv
        (le_of_mul_le_mul_right_pos hm_pos (le_of_eqv hboth))
        (le_of_mul_le_mul_right_pos hm_pos (le_of_eqv hboth.symm))
    exact le_of_eqv_right hsum heq
  have hlen_m : famErrs.length ≤ mFam := Nat.le_trans hlen hrm
  have hfrac_le_q : le (divNat (mul (ofNat famErrs.length) q) mFam hm) q := by
    apply (divNat_le_iff hm).mpr
    have hm_le := mul_le_mul_of_nonneg_right hq0 (ofNat_le_ofNat hlen_m)
    exact le_of_eqv_right hm_le (mul_comm (ofNat mFam) q)
  exact ⟨hbound1, le_trans hbound1 hfrac_le_q⟩

/-- `FD8b` (Within-family BH step-up threshold monotonicity): for `q > 0` and `0 < R_sel1 ≤ R_sel2`,
    `bbStepupThresh` is strictly increasing in rank `k` and non-decreasing in `R_sel`. -/
theorem fd8b_bb_stepup_threshold_mono (q : RatQ) (rSel1 rSel2 mFam k1 k2 mG : Nat)
    (hq0 : lt zero q) (hm : 0 < mFam) (hmg : 0 < mG)
    (hr : rSel1 ≤ rSel2) (hk : k1 < k2) (hr1pos : 0 < rSel1) :
    lt (bbStepupThresh q rSel1 mFam k1 mG hm hmg) (bbStepupThresh q rSel1 mFam k2 mG hm hmg) ∧
    le (bbStepupThresh q rSel1 mFam k1 mG hm hmg) (bbStepupThresh q rSel2 mFam k1 mG hm hmg) := by
  unfold bbStepupThresh
  have hqeff_pos : lt zero (bbStage2Level q rSel1 mFam hm) := by
    unfold bbStage2Level
    exact divNat_pos (mul_pos hq0 (ofNat_pos hr1pos)) mFam hm
  have hstrict_k : lt (divNat (mul (ofNat k1) (bbStage2Level q rSel1 mFam hm)) mG hmg)
                      (divNat (mul (ofNat k2) (bbStage2Level q rSel1 mFam hm)) mG hmg) :=
    divNat_lt_divNat (mul_lt_mul_of_pos_right hqeff_pos (ofNat_lt_ofNat hk)) mG hmg
  have hqeff_mono : le (bbStage2Level q rSel1 mFam hm) (bbStage2Level q rSel2 mFam hm) := by
    unfold bbStage2Level
    exact divNat_le_divNat (mul_le_mul_of_nonneg_left (le_of_lt hq0) (ofNat_le_ofNat hr)) mFam hm
  have hmono_r : le (divNat (mul (ofNat k1) (bbStage2Level q rSel1 mFam hm)) mG hmg)
                    (divNat (mul (ofNat k1) (bbStage2Level q rSel2 mFam hm)) mG hmg) :=
    divNat_le_divNat (mul_le_mul_of_nonneg_left (ofNat_nonneg k1) hqeff_mono) mG hmg
  exact ⟨hstrict_k, hmono_r⟩

/-- Constructive refutation of `BUG8a`: omitting `R_sel / M = 2 / 10` at `q = 1/20` inflates
    the Stage-2 selective threshold by `5×` (`1/20` vs certified `1/100`). -/
theorem bug8a_unadjusted_stage2_inflates_fdr :
    lt (bbStage2Level twentieth 2 10 (by decide)) twentieth ∧
    eqv (mul (ofNat 5) (bbStage2Level twentieth 2 10 (by decide))) twentieth := by
  decide

/-- Constructive refutation of `BUG8b`: forged overselection `R_sel = 12 > M = 10` at `q = 1/20`
    pushes `bbStage2Level = 3/50 > 1/20`, breaching the target FDR level `q`. -/
theorem bug8b_overselect_family_breach :
    lt twentieth (bbStage2Level twentieth 12 10 (by decide)) := by
  decide

end FD8
end FDRCert
