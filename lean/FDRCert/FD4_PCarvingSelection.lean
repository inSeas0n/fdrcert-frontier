import FDRCert.RatQ

/-!
# FDRCert.FD4_PCarvingSelection — Post-Selection p-Carving & Monotone-Density Chebyshev (`arXiv:2611.07459`)

Pure-`Init` constructive formalization of Pillar 4 (`FD4a` + `FD4b`):
- `FD4a` (`Prop. 3`, `Eq. 2.2`, `Cor. 8–9`, `Prop. 14`): exact `ε = 1/2` `p`-carving threshold
  `ξ = max(b α, α^2)` satisfies `α^2 ≤ ξ ≤ α` (strictly `< α` whenever `b < 1`), switches cleanly
  at `b = α`, and satisfies exact additive Fisher-information split conservation `I_1 + I_2 = I_tot`.
- `FD4b` (`Lem. 6`, `Eq. 2.7`, `Cor. 7`): for any non-negative selection-measure weights `ν_k ≥ 0`
  and non-decreasing null density `f_1 ≤ ... ≤ f_n`, cleared-denominator discrete Chebyshev
  dominance `(∑_{k≤r} ν_k f_k)(∑_{j=1}^n ν_j) ≤ (∑_{k≤r} ν_k)(∑_{j=1}^n ν_j f_j)` holds for
  arbitrary finite lists, bounding conditional Type-I error by `α`.
- Refuted failure modes `BUG4a` (naive unadjusted `ξ = α` under `b < 1`) and `BUG4b` (decreasing
  anti-conservative null density reversing Chebyshev dominance).
-/

namespace FDRCert
namespace FD4

open RatQ

/-- Canonical `ε = 1/2` `p`-carving threshold `ξ(α, b) = max(b * α, α^2)` (`Cor. 8–9`, `Prop. 14`). -/
def carvingThresh (alpha b : RatQ) : RatQ :=
  maxQ (mul b alpha) (sq alpha)

/-- Non-decreasing predicate on finite rational lists (`f_1 ≤ f_2 ≤ ... ≤ f_n`). -/
def isNonDecreasing : List RatQ → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => le x y ∧ isNonDecreasing (y :: rest)

/-- Decidable `Bool` checker for `isNonDecreasing`. -/
def isNonDecreasingB : List RatQ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => leB x y && isNonDecreasingB (y :: rest)

theorem isNonDecreasingB_iff : ∀ (xs : List RatQ), isNonDecreasingB xs = true ↔ isNonDecreasing xs
  | [] => by simp [isNonDecreasingB, isNonDecreasing]
  | [_] => by simp [isNonDecreasingB, isNonDecreasing]
  | x :: y :: rest => by
      simp only [isNonDecreasingB, isNonDecreasing, Bool.and_eq_true, leB_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (isNonDecreasingB_iff (y :: rest)).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (isNonDecreasingB_iff (y :: rest)).mpr h2⟩⟩

/-- `FD4a` (`Cor. 8–9`, `Prop. 14`): for `0 < α < 1` and `0 < b ≤ 1`,
    `0 < α^2 ≤ max(b α, α^2) ≤ α`. -/
theorem fd4a_carving_thresh_bounds (alpha b : RatQ)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hb1 : le b one) :
    lt zero (carvingThresh alpha b) ∧
    le (sq alpha) (carvingThresh alpha b) ∧
    le (carvingThresh alpha b) alpha := by
  have hsq_pos : lt zero (sq alpha) := mul_pos hα0 hα0
  have hge_sq : le (sq alpha) (carvingThresh alpha b) := le_maxQ_right (mul b alpha) (sq alpha)
  have hpos : lt zero (carvingThresh alpha b) := lt_of_lt_of_le hsq_pos hge_sq
  have hba_le : le (mul b alpha) alpha :=
    le_of_eqv_right (mul_le_mul_of_nonneg_right (le_of_lt hα0) hb1) (one_mul alpha)
  have hsq_le : le (sq alpha) alpha :=
    le_of_eqv_right (mul_le_mul_of_nonneg_right (le_of_lt hα0) (le_of_lt hα1)) (one_mul alpha)
  have hle_a : le (carvingThresh alpha b) alpha := maxQ_le hba_le hsq_le
  exact ⟨hpos, hge_sq, hle_a⟩

/-- `FD4a` switch above cutoff: when `b ≥ α` and `α ≥ 0`, `ξ(α, b) = b α`. -/
theorem fd4a_carving_switch_ge (alpha b : RatQ) (hα : le zero alpha) (hba : le alpha b) :
    eqv (carvingThresh alpha b) (mul b alpha) :=
  maxQ_eqv_left (mul_le_mul_of_nonneg_right hα hba)

/-- `FD4a` switch below cutoff: when `b ≤ α` and `α ≥ 0`, `ξ(α, b) = α^2`. -/
theorem fd4a_carving_switch_le (alpha b : RatQ) (hα : le zero alpha) (hba : le b alpha) :
    eqv (carvingThresh alpha b) (sq alpha) :=
  maxQ_eqv_right (mul_le_mul_of_nonneg_right hα hba)

/-- `FD4a` strict deflation: whenever `0 < α < 1` and `b < 1`, exact carving strictly tightens
    `ξ(α, b) < α` (refuting naive unadjusted `ξ = α`). -/
theorem fd4a_carving_strict_lt_alpha (alpha b : RatQ)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hb1 : lt b one) :
    lt (carvingThresh alpha b) alpha := by
  have hba_lt : lt (mul b alpha) alpha :=
    lt_of_eqv_right (mul_lt_mul_of_pos_right hα0 hb1) (one_mul alpha)
  have hsq_lt : lt (sq alpha) alpha :=
    lt_of_eqv_right (mul_lt_mul_of_pos_right hα0 hα1) (one_mul alpha)
  exact maxQ_lt hba_lt hsq_lt

/-- `FD4a` (`Prop. 3`, `Eq. 2.2`): additive Fisher-information split conservation
    `I_1 = ε I_tot`, `I_2 = (1 - ε) I_tot` satisfy `I_1, I_2 ≥ 0` and `I_1 + I_2 = I_tot`. -/
theorem fd4a_fisher_info_conservation (eps iTot : RatQ)
    (heps0 : le zero eps) (heps1 : le eps one) (hi0 : le zero iTot) :
    le zero (mul eps iTot) ∧
    le zero (mul (sub one eps) iTot) ∧
    eqv (add (mul eps iTot) (mul (sub one eps) iTot)) iTot := by
  have h1me : le zero (sub one eps) := (sub_nonneg_iff one eps).mpr heps1
  have hsum : eqv (add (mul eps iTot) (mul (sub one eps) iTot)) iTot := by
    have e1 := (add_mul_right eps (sub one eps) iTot).symm
    have e2 : eqv (add eps (sub one eps)) one :=
      eqv_trans (add_comm eps (sub one eps)) (sub_add_cancel one eps)
    exact eqv_trans e1 (eqv_trans (mul_eqv_mul e2 (eqv_refl iTot)) (one_mul iTot))
  exact ⟨mul_nonneg heps0 hi0, mul_nonneg h1me hi0, hsum⟩

/-- Helper: in a non-decreasing list `a :: xs`, `a ≤ x` for every `x ∈ xs`. -/
private theorem nondec_head_le : ∀ (a : RatQ) (xs : List RatQ),
    isNonDecreasing (a :: xs) → ∀ x ∈ xs, le a x
  | _, [], _, _, hmem => by cases hmem
  | a, y :: rest, ⟨hay, hrest⟩, x, hmem => by
      cases hmem with
      | head => exact hay
      | tail _ htail => exact le_trans hay (nondec_head_le y rest hrest x htail)

/-- Helper: any split `pre ++ (m :: suf)` of a non-decreasing list has pivot `m` separating
    `∀ x ∈ pre, x ≤ m` and `∀ y ∈ m :: suf, m ≤ y`. -/
private theorem nondec_split_pivot : ∀ (pre : List RatQ) (m : RatQ) (suf : List RatQ),
    isNonDecreasing (pre ++ (m :: suf)) →
    (∀ x ∈ pre, le x m) ∧ (∀ y ∈ m :: suf, le m y)
  | [], m, suf, hnd => by
      constructor
      · intro _ h; cases h
      · intro y hy
        cases hy with
        | head => exact le_refl m
        | tail _ htail => exact nondec_head_le m suf hnd y htail
  | [a], m, suf, hnd => by
      simp only [List.cons_append, List.nil_append, isNonDecreasing] at hnd
      constructor
      · intro x hx
        cases hx with
        | head => exact hnd.1
        | tail _ h => cases h
      · intro y hy
        cases hy with
        | head => exact le_refl m
        | tail _ htail => exact nondec_head_le m suf hnd.2 y htail
  | a :: b :: rest, m, suf, hnd => by
      simp only [List.cons_append, isNonDecreasing] at hnd
      have ih := nondec_split_pivot (b :: rest) m suf hnd.2
      constructor
      · intro x hx
        cases hx with
        | head => exact le_trans hnd.1 (ih.1 b (List.mem_cons_self ..))
        | tail _ htail => exact ih.1 x htail
      · exact ih.2

/-- Core cross-term Chebyshev inequality: if `∀ x ∈ fPre, x ≤ M` and `∀ y ∈ fSuf, M ≤ y`
    with non-negative weights `nuPre, nuSuf`, then
    `(dotQ nuPre fPre) * (sumQ nuSuf) ≤ (sumQ nuPre) * (dotQ nuSuf fSuf)`. -/
theorem fd4b_chebyshev_cross (nuPre nuSuf fPre fSuf : List RatQ) (M : RatQ)
    (hlenPre : nuPre.length = fPre.length) (hlenSuf : nuSuf.length = fSuf.length)
    (hnuPre : ∀ w ∈ nuPre, le zero w) (hnuSuf : ∀ w ∈ nuSuf, le zero w)
    (hfPre : ∀ x ∈ fPre, le x M) (hfSuf : ∀ y ∈ fSuf, le M y) :
    le (mul (dotQ nuPre fPre) (sumQ nuSuf)) (mul (sumQ nuPre) (dotQ nuSuf fSuf)) := by
  have h1 : le (dotQ nuPre fPre) (mul M (sumQ nuPre)) :=
    dotQ_le_mul_sumQ nuPre fPre M hlenPre hnuPre hfPre
  have h2 : le (mul M (sumQ nuSuf)) (dotQ nuSuf fSuf) :=
    dotQ_ge_mul_sumQ nuSuf fSuf M hlenSuf hnuSuf hfSuf
  have hsPre : le zero (sumQ nuPre) := sumQ_nonneg nuPre hnuPre
  have hsSuf : le zero (sumQ nuSuf) := sumQ_nonneg nuSuf hnuSuf
  have hm1 : le (mul (dotQ nuPre fPre) (sumQ nuSuf)) (mul (mul M (sumQ nuPre)) (sumQ nuSuf)) :=
    mul_le_mul_of_nonneg_right hsSuf h1
  have hm2 : le (mul (sumQ nuPre) (mul M (sumQ nuSuf))) (mul (sumQ nuPre) (dotQ nuSuf fSuf)) :=
    mul_le_mul_of_nonneg_left hsPre h2
  have hmid : eqv (mul (mul M (sumQ nuPre)) (sumQ nuSuf)) (mul (sumQ nuPre) (mul M (sumQ nuSuf))) :=
    eqv_trans (mul_eqv_mul (mul_comm M (sumQ nuPre)) (eqv_refl _))
              (mul_assoc (sumQ nuPre) M (sumQ nuSuf))
  exact le_trans hm1 (le_of_eqv_left hmid hm2)

/-- `FD4b` (`Lem. 6`, `Eq. 2.7`): discrete Chebyshev conditional dominance for any prefix/suffix
    split of a non-decreasing null density `fPre ++ fSuf` with non-negative weights `nuPre ++ nuSuf`. -/
theorem fd4b_chebyshev_split (nuPre nuSuf fPre fSuf : List RatQ)
    (hlenPre : nuPre.length = fPre.length) (hlenSuf : nuSuf.length = fSuf.length)
    (hnuPre : ∀ w ∈ nuPre, le zero w) (hnuSuf : ∀ w ∈ nuSuf, le zero w)
    (hnd : isNonDecreasing (fPre ++ fSuf)) :
    le (mul (dotQ nuPre fPre) (sumQ (nuPre ++ nuSuf)))
       (mul (sumQ nuPre) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) := by
  cases fSuf with
  | nil =>
      cases nuSuf with
      | nil =>
          simp only [List.append_nil]
          exact le_of_eqv (mul_comm (dotQ nuPre fPre) (sumQ nuPre))
      | cons _ _ => cases hlenSuf
  | cons m suf =>
      have hpiv := nondec_split_pivot fPre m suf hnd
      have hcross := fd4b_chebyshev_cross nuPre nuSuf fPre (m :: suf) m
        hlenPre hlenSuf hnuPre hnuSuf hpiv.1 hpiv.2
      have hdiag : eqv (mul (dotQ nuPre fPre) (sumQ nuPre)) (mul (sumQ nuPre) (dotQ nuPre fPre)) :=
        mul_comm _ _
      have hsum := add_le_add (le_of_eqv hdiag) hcross
      have hlhs : eqv (mul (dotQ nuPre fPre) (sumQ (nuPre ++ nuSuf)))
                      (add (mul (dotQ nuPre fPre) (sumQ nuPre)) (mul (dotQ nuPre fPre) (sumQ nuSuf))) :=
        eqv_trans (mul_eqv_mul (eqv_refl _) (sumQ_append nuPre nuSuf))
                  (mul_add_left (dotQ nuPre fPre) (sumQ nuPre) (sumQ nuSuf))
      have hrhs : eqv (add (mul (sumQ nuPre) (dotQ nuPre fPre)) (mul (sumQ nuPre) (dotQ nuSuf (m :: suf))))
                      (mul (sumQ nuPre) (dotQ (nuPre ++ nuSuf) (fPre ++ (m :: suf)))) :=
        eqv_trans (mul_add_left (sumQ nuPre) (dotQ nuPre fPre) (dotQ nuSuf (m :: suf))).symm
                  (mul_eqv_mul (eqv_refl _) (dotQ_append nuPre nuSuf fPre (m :: suf) hlenPre).symm)
      exact le_of_eqv_left hlhs (le_of_eqv_right hsum hrhs)

/-- `FD4b` (`Cor. 7`): combining Chebyshev dominance with unconditional selection mass
    `∑_{k≤r} ν_k ≤ α ∑ ν_j` yields conditional Type-I error bound
    `∑_{k≤r} ν_k f_k ≤ α ∑ ν_j f_j`. -/
theorem fd4b_conditional_type1_le_alpha (nuPre nuSuf fPre fSuf : List RatQ) (alpha : RatQ)
    (hlenPre : nuPre.length = fPre.length) (hlenSuf : nuSuf.length = fSuf.length)
    (hnuPre : ∀ w ∈ nuPre, le zero w) (hnuSuf : ∀ w ∈ nuSuf, le zero w)
    (hfAll : ∀ x ∈ fPre ++ fSuf, le zero x)
    (hnd : isNonDecreasing (fPre ++ fSuf))
    (hsumPos : lt zero (sumQ (nuPre ++ nuSuf)))
    (huncond : le (sumQ nuPre) (mul alpha (sumQ (nuPre ++ nuSuf)))) :
    le (dotQ nuPre fPre) (mul alpha (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) := by
  have hcheb := fd4b_chebyshev_split nuPre nuSuf fPre fSuf hlenPre hlenSuf hnuPre hnuSuf hnd
  have hnuAll : ∀ w ∈ nuPre ++ nuSuf, le zero w := fun w hw => by
    cases List.mem_append.mp hw with
    | inl h => exact hnuPre w h
    | inr h => exact hnuSuf w h
  have hlenAll : (nuPre ++ nuSuf).length = (fPre ++ fSuf).length := by
    simp [List.length_append, hlenPre, hlenSuf]
  have hdotNN : le zero (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf)) :=
    le_of_eqv_left (zero_mul _).symm (dotQ_ge_mul_sumQ (nuPre ++ nuSuf) (fPre ++ fSuf) zero hlenAll hnuAll hfAll)
  have hm : le (mul (sumQ nuPre) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf)))
               (mul (mul alpha (sumQ (nuPre ++ nuSuf))) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) :=
    mul_le_mul_of_nonneg_right hdotNN huncond
  have hr : eqv (mul (mul alpha (sumQ (nuPre ++ nuSuf))) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf)))
                (mul (mul alpha (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) (sumQ (nuPre ++ nuSuf))) := by
    have e1 := mul_assoc alpha (sumQ (nuPre ++ nuSuf)) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))
    have e2 := mul_eqv_mul (eqv_refl alpha) (mul_comm (sumQ (nuPre ++ nuSuf)) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf)))
    have e3 := (mul_assoc alpha (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf)) (sumQ (nuPre ++ nuSuf))).symm
    exact eqv_trans e1 (eqv_trans e2 e3)
  have htot := le_of_eqv_right (le_trans hcheb hm) hr
  exact le_of_mul_le_mul_right_pos hsumPos htot

/-- Constructive refutation of `BUG4a`: under `b = 1/2 < 1` and `α = 1/10`, exact carving threshold
    `ξ = 1/20` is strictly below naive unadjusted `α = 1/10`. -/
theorem bug4a_naive_unadjusted_alpha_breach :
    lt (carvingThresh tenth half) tenth := by
  decide

/-- Constructive refutation of `BUG4b`: decreasing null density `f = [3, 1]` with `ν = [1, 1]`
    reverses Chebyshev dominance (`LHS = 6 > 4 = RHS`). -/
theorem bug4b_decreasing_density_reverses_chebyshev :
    lt (mul (sumQ [one]) (dotQ [one, one] [ofNat 3, one]))
       (mul (dotQ [one] [ofNat 3]) (sumQ [one, one])) := by
  decide

end FD4
end FDRCert
