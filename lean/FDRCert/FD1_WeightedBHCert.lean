import FDRCert.RatQ

/-!
# FDRCert.FD1_WeightedBHCert — Certified Two-Branch Weighted Benjamini–Hochberg (`arXiv:2611.33892`)

Pure-`Init` constructive formalization of Pillar 1 (`FD1a` + `FD1b`):
- `FD1a` (`Eq. 3.1`, `Thm. 4.7`): calibrated fallback level `q° = (q - β) / (1 - β)`, exact
  calibration identity `q° + (1 - q°)β = q`, and certified two-branch mixture risk control
  `c * f_w + (1 - c) * f_0 ≤ q` whenever `f_w ≤ q` or `c ≤ β`.
- `FD1b` (`Assump. 2.3`, `Lem. 3.1`, `Thm. 4.8`): admissible weight-budget conservation
  `∑ w_i = m`, self-consistent weighted step-up rejection sum `∑_{i∈R} (p_i / w_i) ≤ α K^2 / m`,
  and TV-Lipschitz boundary margin `Q_0(C=1) ≤ β + δ`.
- Refuted failure modes `BUG1a` (uncalibrated fallback `f_0 = q`) and `BUG1b` (inflated weight sum
  `∑ w_i > m`).
-/

namespace FDRCert
namespace FD1

open RatQ

/-- Certified two-branch mixture risk `c * f_w + (1 - c) * f_0`. -/
def mixtureRisk (c fw f0 : RatQ) : RatQ :=
  add (mul c fw) (mul (sub one c) f0)

/-- Calibrated fallback level `q° = (q - β) / (1 - β)` (`Eq. 3.1`). -/
def calibratedFallback (q beta : RatQ) (hbeta1 : lt beta one) : RatQ :=
  divPos (sub q beta) (sub one beta) ((sub_pos_iff one beta).mpr hbeta1)

/-- Admissible weight budget (`Assump. 2.3`): `w_i ≥ 0` and `∑ w_i = m`. -/
def weightBudgetValid (ws : List RatQ) (m : Nat) : Prop :=
  (∀ w ∈ ws, le zero w) ∧ eqv (sumQ ws) (ofNat m)

/-- Exact calibration identity (`Eq. 3.1`): `q° (1 - β) = q - β → q° + (1 - q°)β = q`. -/
theorem fd1a_calibration_identity (q beta q0 : RatQ)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta)) :
    eqv (add q0 (mul (sub one q0) beta)) q := by
  have h1 : eqv (mul q0 (sub one beta)) (sub q0 (mul q0 beta)) :=
    eqv_trans (mul_sub_left q0 one beta) (sub_eqv_sub (mul_one q0) (eqv_refl _))
  have h2 : eqv (sub q0 (mul q0 beta)) (sub q beta) := eqv_trans h1.symm hcal
  have h3 : eqv (add (sub q0 (mul q0 beta)) beta) q :=
    eqv_trans (add_eqv_add h2 (eqv_refl beta)) (sub_add_cancel q beta)
  have h4 : eqv (add q0 (mul (sub one q0) beta)) (add (sub q0 (mul q0 beta)) beta) := by
    have hd : eqv (mul (sub one q0) beta) (sub beta (mul q0 beta)) :=
      eqv_trans (sub_mul_right one q0 beta) (sub_eqv_sub (one_mul beta) (eqv_refl _))
    have hstep1 : eqv (add q0 (mul (sub one q0) beta)) (add q0 (sub beta (mul q0 beta))) :=
      add_eqv_add (eqv_refl q0) hd
    have hstep2 : eqv (add q0 (sub beta (mul q0 beta))) (add (add q0 beta) (neg (mul q0 beta))) :=
      (add_assoc q0 beta (neg (mul q0 beta))).symm
    have hstep3 : eqv (add (add q0 beta) (neg (mul q0 beta)))
                      (add (add q0 (neg (mul q0 beta))) beta) := by
      have ha1 := add_assoc q0 beta (neg (mul q0 beta))
      have ha2 := add_eqv_add (eqv_refl q0) (add_comm beta (neg (mul q0 beta)))
      have ha3 := (add_assoc q0 (neg (mul q0 beta)) beta).symm
      exact eqv_trans ha1 (eqv_trans ha2 ha3)
    exact eqv_trans hstep1 (eqv_trans hstep2 hstep3)
  exact eqv_trans h4 h3

/-- `calibratedFallback` satisfies `q° (1 - β) = q - β` identically. -/
theorem fd1a_calibrated_fallback_eq (q beta : RatQ) (hbeta1 : lt beta one) :
    eqv (mul (calibratedFallback q beta hbeta1) (sub one beta)) (sub q beta) :=
  mul_divPos_cancel (sub q beta) (sub one beta) ((sub_pos_iff one beta).mpr hbeta1)

/-- For `0 < β < q < 1`, calibrated `q°` satisfies `0 < q° < q < 1`. -/
theorem fd1a_calibrated_fallback_bounds (q beta q0 : RatQ)
    (hb0 : lt zero beta) (hbq : lt beta q) (hq1 : lt q one)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta)) :
    lt zero q0 ∧ lt q0 q ∧ lt q0 one := by
  have h1mb_pos : lt zero (sub one beta) := (sub_pos_iff one beta).mpr (lt_trans hbq hq1)
  have hqmb_pos : lt zero (sub q beta) := (sub_pos_iff q beta).mpr hbq
  have hq0_pos : lt zero q0 := by
    have hm : lt (mul zero (sub one beta)) (mul q0 (sub one beta)) :=
      lt_of_eqv_left (zero_mul _) (lt_of_eqv_right hqmb_pos hcal.symm)
    exact lt_of_mul_lt_mul_right_pos h1mb_pos hm
  have hq0_lt_one : lt q0 one := by
    have hsub : lt (sub q beta) (sub one beta) := sub_lt_sub_of_lt_of_le hq1 (le_refl beta)
    have hm : lt (mul q0 (sub one beta)) (mul one (sub one beta)) :=
      lt_of_eqv_left hcal (lt_of_eqv_right hsub (one_mul _).symm)
    exact lt_of_mul_lt_mul_right_pos h1mb_pos hm
  have hq0_lt_q : lt q0 q := by
    have hid := fd1a_calibration_identity q beta q0 hcal
    have h1mq0_pos : lt zero (sub one q0) := (sub_pos_iff one q0).mpr hq0_lt_one
    have hprod_pos : lt zero (mul (sub one q0) beta) := mul_pos h1mq0_pos hb0
    have hadd_lt : lt (add q0 zero) (add q0 (mul (sub one q0) beta)) :=
      add_lt_add_of_le_of_lt (le_refl q0) hprod_pos
    exact lt_of_eqv_left (add_zero q0).symm (lt_of_eqv_right hadd_lt hid)
  exact ⟨hq0_pos, hq0_lt_q, hq0_lt_one⟩

/-- Branch 1 of `Thm. 4.7`: when weighted branch controls FDR (`f_w ≤ q`) and `f_0 ≤ q° ≤ q`,
    certified mixture risk stays `≤ q`. -/
theorem fd1a_mixture_risk_weighted_branch (c fw f0 q0 q : RatQ)
    (hc0 : le zero c) (hc1 : le c one)
    (hfw : le fw q) (hf0 : le f0 q0) (hq0q : le q0 q) :
    le (mixtureRisk c fw f0) q := by
  have h1mc : le zero (sub one c) := (sub_nonneg_iff one c).mpr hc1
  have hf0q : le f0 q := le_trans hf0 hq0q
  have h1 : le (mul c fw) (mul c q) := mul_le_mul_of_nonneg_left hc0 hfw
  have h2 : le (mul (sub one c) f0) (mul (sub one c) q) := mul_le_mul_of_nonneg_left h1mc hf0q
  have hsum : le (mixtureRisk c fw f0) (add (mul c q) (mul (sub one c) q)) := add_le_add h1 h2
  have hcomb : eqv (add (mul c q) (mul (sub one c) q)) q := by
    have hd := (add_mul_right c (sub one c) q).symm
    have hc_sum : eqv (add c (sub one c)) one :=
      eqv_trans (add_comm c (sub one c)) (sub_add_cancel one c)
    exact eqv_trans hd (eqv_trans (mul_eqv_mul hc_sum (eqv_refl q)) (one_mul q))
  exact le_of_eqv_right hsum hcomb

/-- Branch 2 of `Thm. 4.7`: when false-certification probability satisfies `c ≤ β` and
    `f_w ≤ 1`, `f_0 ≤ q°`, exact calibration forces `c f_w + (1 - c) f_0 ≤ q`. -/
theorem fd1a_mixture_risk_false_cert_branch (c fw f0 q0 beta q : RatQ)
    (hc0 : le zero c) (hcb : le c beta) (hfw1 : le fw one) (hf0 : le f0 q0)
    (hb0 : lt zero beta) (hbq : lt beta q) (hq1 : lt q one)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta)) :
    le (mixtureRisk c fw f0) q := by
  have hbnds := fd1a_calibrated_fallback_bounds q beta q0 hb0 hbq hq1 hcal
  have hc1 : le c one := le_trans hcb (le_of_lt (lt_trans hbq hq1))
  have h1mc : le zero (sub one c) := (sub_nonneg_iff one c).mpr hc1
  have h1 : le (mul c fw) c := le_of_eqv_right (mul_le_mul_of_nonneg_left hc0 hfw1) (mul_one c)
  have h2 : le (mul (sub one c) f0) (mul (sub one c) q0) := mul_le_mul_of_nonneg_left h1mc hf0
  have hstep1 : le (mixtureRisk c fw f0) (add c (mul (sub one c) q0)) := add_le_add h1 h2
  have hrew : eqv (add c (mul (sub one c) q0)) (add q0 (mul c (sub one q0))) := by
    have d1 : eqv (mul (sub one c) q0) (sub q0 (mul c q0)) :=
      eqv_trans (sub_mul_right one c q0) (sub_eqv_sub (one_mul q0) (eqv_refl _))
    have d2 : eqv (mul c (sub one q0)) (sub c (mul c q0)) :=
      eqv_trans (mul_sub_left c one q0) (sub_eqv_sub (mul_one c) (eqv_refl _))
    have lhs_e : eqv (add c (mul (sub one c) q0)) (add (add c q0) (neg (mul c q0))) :=
      eqv_trans (add_eqv_add (eqv_refl c) d1) (add_assoc c q0 (neg (mul c q0))).symm
    have rhs_e : eqv (add q0 (mul c (sub one q0))) (add (add q0 c) (neg (mul c q0))) :=
      eqv_trans (add_eqv_add (eqv_refl q0) d2) (add_assoc q0 c (neg (mul c q0))).symm
    exact eqv_trans lhs_e (eqv_trans (add_eqv_add (add_comm c q0) (eqv_refl _)) rhs_e.symm)
  have h1mq0 : le zero (sub one q0) := (sub_nonneg_iff one q0).mpr (le_of_lt hbnds.2.2)
  have hmon : le (add q0 (mul c (sub one q0))) (add q0 (mul beta (sub one q0))) :=
    add_le_add (le_refl q0) (mul_le_mul_of_nonneg_right h1mq0 hcb)
  have hcomm : eqv (add q0 (mul beta (sub one q0))) (add q0 (mul (sub one q0) beta)) :=
    add_eqv_add (eqv_refl q0) (mul_comm beta (sub one q0))
  have hid := fd1a_calibration_identity q beta q0 hcal
  exact le_trans hstep1 (le_of_eqv_left hrew (le_of_eqv_right hmon (eqv_trans hcomm hid)))

/-- Unified `Thm. 4.7` (`FD1a`): exact two-branch conditional FDR control under calibrated
    fallback `q°`. -/
theorem fd1a_certified_two_branch_fdr (c fw f0 q0 beta q : RatQ)
    (hc0 : le zero c) (hc1 : le c one)
    (hfw1 : le fw one) (hf0 : le f0 q0)
    (hb0 : lt zero beta) (hbq : lt beta q) (hq1 : lt q one)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta))
    (hbranch : le fw q ∨ le c beta) :
    le (mixtureRisk c fw f0) q := by
  cases hbranch with
  | inl hfw =>
    have hbnds := fd1a_calibrated_fallback_bounds q beta q0 hb0 hbq hq1 hcal
    exact fd1a_mixture_risk_weighted_branch c fw f0 q0 q hc0 hc1 hfw hf0 (le_of_lt hbnds.2.1)
  | inr hcb =>
    exact fd1a_mixture_risk_false_cert_branch c fw f0 q0 beta q hc0 hcb hfw1 hf0 hb0 hbq hq1 hcal

/-- `FD1b` (`Lem. 3.1` single-term): self-consistency `m * p_i ≤ α * w_i * K` with `w_i > 0`
    and `w_i * r_i = p_i` certifies cleared-denominator `m * r_i ≤ α * K`. -/
theorem fd1b_self_consistent_single (m K : Nat) (alpha p w ratio : RatQ)
    (hw : lt zero w) (hratio : eqv (mul w ratio) p)
    (hsc : le (mul (ofNat m) p) (mul (mul alpha w) (ofNat K))) :
    le (mul (ofNat m) ratio) (mul alpha (ofNat K)) := by
  have lhs_eq : eqv (mul (mul (ofNat m) ratio) w) (mul (ofNat m) p) := by
    have e1 := mul_assoc (ofNat m) ratio w
    have e2 := mul_eqv_mul (eqv_refl (ofNat m)) (eqv_trans (mul_comm ratio w) hratio)
    exact eqv_trans e1 e2
  have rhs_eq : eqv (mul (mul alpha (ofNat K)) w) (mul (mul alpha w) (ofNat K)) := by
    have e1 := mul_assoc alpha (ofNat K) w
    have e2 := mul_eqv_mul (eqv_refl alpha) (mul_comm (ofNat K) w)
    have e3 := (mul_assoc alpha w (ofNat K)).symm
    exact eqv_trans e1 (eqv_trans e2 e3)
  have hm : le (mul (mul (ofNat m) ratio) w) (mul (mul alpha (ofNat K)) w) :=
    le_of_eqv_left lhs_eq (le_of_eqv_right hsc rhs_eq.symm)
  exact le_of_mul_le_mul_right_pos hw hm

/-- `FD1b` (`Lem. 3.1` finite-set sum): for any rejected ratio list `ratios` of length `K`
    where each `m * r_i ≤ α * K`, cleared-denominator weighted sum satisfies
    `m * ∑ r_i ≤ α * K^2`. -/
theorem fd1b_self_consistent_weighted_sum (m : Nat) (alpha : RatQ) (ratios : List RatQ)
    (heach : ∀ r ∈ ratios, le (mul (ofNat m) r) (mul alpha (ofNat ratios.length))) :
    le (mul (ofNat m) (sumQ ratios)) (mul alpha (ofNat (ratios.length * ratios.length))) := by
  let K := ratios.length
  have hmap : le (sumQ (ratios.map (fun r => mul r (ofNat m))))
                 (mul (ofNat K) (mul alpha (ofNat K))) := by
    have hlen : (ratios.map (fun r => mul r (ofNat m))).length = K := List.length_map ..
    have hconst := sumQ_const_le (ratios.map (fun r => mul r (ofNat m))) (mul alpha (ofNat K)) (by
      intro x hx
      cases List.mem_map.mp hx with
      | intro r hr =>
        rw [← hr.2]
        exact le_of_eqv_left (mul_comm r (ofNat m)) (heach r hr.1))
    rw [hlen] at hconst
    exact hconst
  have hlhs : eqv (mul (ofNat m) (sumQ ratios)) (sumQ (ratios.map (fun r => mul r (ofNat m)))) :=
    eqv_trans (mul_comm (ofNat m) (sumQ ratios)) (sumQ_map_mul_right (ofNat m) ratios).symm
  have hrhs : eqv (mul (ofNat K) (mul alpha (ofNat K))) (mul alpha (ofNat (K * K))) := by
    have e1 := (mul_assoc (ofNat K) alpha (ofNat K)).symm
    have e2 := mul_eqv_mul (mul_comm (ofNat K) alpha) (eqv_refl (ofNat K))
    have e3 := mul_assoc alpha (ofNat K) (ofNat K)
    have e4 := mul_eqv_mul (eqv_refl alpha) (ofNat_mul K K).symm
    exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))
  exact le_of_eqv_left hlhs (le_of_eqv_right hmap hrhs)

/-- `FD1b` (`Thm. 4.8`): TV-Lipschitz boundary margin `|Q_0 - Q_r| ≤ δ` and `Q_r ≤ β`
    imply `Q_0(C = 1) ≤ β + δ`. -/
theorem fd1b_tv_boundary_margin (q0 qr beta delta : RatQ)
    (htv : le (absQ (sub q0 qr)) delta) (hqr : le qr beta) :
    le q0 (add beta delta) := by
  have hdiff : le (sub q0 qr) delta := le_trans (le_absQ (sub q0 qr)) htv
  have hsum : le (add (sub q0 qr) qr) (add delta beta) := add_le_add hdiff hqr
  exact le_of_eqv_left (sub_add_cancel q0 qr).symm (le_of_eqv_right hsum (add_comm delta beta))

/-- Constructive refutation of `BUG1a`: uncalibrated fallback `f_0 = q` with `c = β = 1/20`,
    `q = 1/10`, `f_w = 1` breaches `Thm. 4.7` (`mixtureRisk = 29/200 > 1/10 = q`). -/
theorem bug1a_uncalibrated_fallback_breach :
    lt tenth (mixtureRisk twentieth one tenth) := by
  decide

/-- Constructive refutation of `BUG1b`: inflated weight sum `ws = [3/2, 3/2]` exceeds
    admissible budget `m = 2`. -/
theorem bug1b_inflated_weight_budget_witness :
    lt (ofNat 2) (sumQ [mkPos 3 2 (by decide), mkPos 3 2 (by decide)]) := by
  decide

end FD1
end FDRCert
