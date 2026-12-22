import FDRCert.RatQ

/-!
# FDRCert.FD6_ShortlistETDPareto — Shortlist Trust (`ETD@K`) & Singleton-Rescue 2D Pareto Gate

Pure-`Init` constructive formalization of Pillar 6 (`FD6a` + `FD6b`), motivated by AlphaFold Kinome's
label-free shortlist calibration (`doi:10.64898/2026.12.10.772706`):
- `FD6a`: Expected True Discoveries `ETD@K(ps) = ∑_{j=1}^K p_j` and label-free shortlist FDR
  `FDR@K(ps) = 1 - ETD@K(ps) / K` satisfy exact `[0, K]` / `[0, 1]` bounds, exact duality
  `FDR@K + ETD@K / K = 1`, and strict antitonicity (higher `ETD@K` strictly lowers `FDR@K`).
- `FD6b`: The 2D Singleton-Rescue Pareto gate `(ETD@K ≥ τ_etd) ∨ (P_max ≥ τ_max)` soundly rescues
  narrow-specificity high-confidence singletons (e.g., `PINK1`-style targets with `P_max ≥ τ_max`
  and `ETD@K < τ_etd`) while still abstaining on diffuse low-confidence noise (`ETD@K < τ_etd` and
  `∀ p ∈ top-K, p < τ_max`).
- Refuted failure modes `BUG6a` (uncalibrated overconfident scores yielding `ETD@K > K` and
  negative `FDR@K < 0`) and `BUG6b` (pure `ETD@K` gate dropping a high-confidence `PINK1` singleton).
-/

namespace FDRCert
namespace FD6

open RatQ

/-- Exact maximum element of a rational list (`zero` on the empty list). -/
def maxListQ : List RatQ → RatQ
  | [] => zero
  | [x] => x
  | x :: y :: rest => maxQ x (maxListQ (y :: rest))

/-- Expected True Discoveries in the top-`k` shortlist: `ETD@k(ps) = ∑ (ps.take k)`. -/
def etdAtK (ps : List RatQ) (k : Nat) : RatQ :=
  sumQ (ps.take k)

/-- Exact label-free shortlist false discovery rate `FDR@k(ps) = 1 - ETD@k(ps) / k`. -/
def shortlistFDR (ps : List RatQ) (k : Nat) (hk : 0 < k) : RatQ :=
  sub one (divNat (etdAtK ps k) k hk)

/-- 2D Singleton-Rescue Pareto gate: retain iff `ETD@k ≥ τ_etd` or `P_max ≥ τ_max`. -/
def singletonRescueGate (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ) : Bool :=
  leB tauEtd (etdAtK ps k) || leB tauMax (maxListQ (ps.take k))

theorem le_maxListQ : ∀ (xs : List RatQ) (x : RatQ), x ∈ xs → le x (maxListQ xs)
  | [], _, h => by cases h
  | [a], x, h => by
      cases h with
      | head => exact le_refl a
      | tail _ h' => cases h'
  | a :: b :: rest, x, h => by
      unfold maxListQ
      cases h with
      | head => exact le_maxQ_left a (maxListQ (b :: rest))
      | tail _ htail =>
          exact le_trans (le_maxListQ (b :: rest) x htail) (le_maxQ_right a (maxListQ (b :: rest)))

theorem maxListQ_lt : ∀ (xs : List RatQ) (bound : RatQ),
    lt zero bound → (∀ x ∈ xs, lt x bound) → lt (maxListQ xs) bound
  | [], _, h0, _ => h0
  | [a], _, _, hall => hall a (List.mem_cons_self ..)
  | a :: b :: rest, bound, h0, hall => by
      unfold maxListQ
      have ha : lt a bound := hall a (List.mem_cons_self ..)
      have hrest : lt (maxListQ (b :: rest)) bound :=
        maxListQ_lt (b :: rest) bound h0 (fun y hy => hall y (List.mem_cons_of_mem a hy))
      exact maxQ_lt ha hrest

/-- `FD6a` (ETD bounds): if every probability satisfies `0 ≤ p ≤ 1`, then `0 ≤ ETD@k ≤ k`. -/
theorem fd6a_etd_bounds (ps : List RatQ) (k : Nat)
    (hp0 : ∀ p ∈ ps, le zero p) (hp1 : ∀ p ∈ ps, le p one) :
    le zero (etdAtK ps k) ∧ le (etdAtK ps k) (ofNat k) := by
  unfold etdAtK
  have htake0 : ∀ p ∈ ps.take k, le zero p := fun p hp => hp0 p (List.mem_of_mem_take hp)
  have htake1 : ∀ p ∈ ps.take k, le p one := fun p hp => hp1 p (List.mem_of_mem_take hp)
  have hlo : le zero (sumQ (ps.take k)) := sumQ_nonneg (ps.take k) htake0
  have hsum_len : le (sumQ (ps.take k)) (mul (ofNat (ps.take k).length) one) :=
    sumQ_const_le (ps.take k) one htake1
  have hlen_le : (ps.take k).length ≤ k := List.length_take_le k ps
  have hhi : le (sumQ (ps.take k)) (ofNat k) :=
    le_trans (le_of_eqv_right hsum_len (mul_one (ofNat (ps.take k).length))) (ofNat_le_ofNat hlen_le)
  exact ⟨hlo, hhi⟩

/-- `FD6a` (Shortlist-FDR bounds): calibrated probabilities `p ∈ [0, 1]` certify
    `0 ≤ FDR@k ≤ 1`. -/
theorem fd6a_shortlist_fdr_bounds (ps : List RatQ) (k : Nat) (hk : 0 < k)
    (hp0 : ∀ p ∈ ps, le zero p) (hp1 : ∀ p ∈ ps, le p one) :
    le zero (shortlistFDR ps k hk) ∧ le (shortlistFDR ps k hk) one := by
  have hb := fd6a_etd_bounds ps k hp0 hp1
  unfold shortlistFDR
  have hdiv_lo : le zero (divNat (etdAtK ps k) k hk) := divNat_nonneg hb.1 k hk
  have hdiv_hi : le (divNat (etdAtK ps k) k hk) one :=
    (divNat_le_iff hk).mpr (le_of_eqv_right hb.2 (one_mul (ofNat k)).symm)
  have hfdr_lo : le zero (sub one (divNat (etdAtK ps k) k hk)) :=
    (sub_nonneg_iff one (divNat (etdAtK ps k) k hk)).mpr hdiv_hi
  have hfdr_hi : le (sub one (divNat (etdAtK ps k) k hk)) one :=
    le_of_eqv_right (sub_le_sub (le_refl one) hdiv_lo) (sub_zero one)
  exact ⟨hfdr_lo, hfdr_hi⟩

/-- `FD6a` (Exact ETD/FDR duality): `FDR@k(ps) + ETD@k(ps) / k = 1`. -/
theorem fd6a_etd_fdr_duality (ps : List RatQ) (k : Nat) (hk : 0 < k) :
    eqv (add (shortlistFDR ps k hk) (divNat (etdAtK ps k) k hk)) one :=
  sub_add_cancel one (divNat (etdAtK ps k) k hk)

/-- `FD6a` (Strict antitonicity): strictly higher `ETD@k` strictly reduces `FDR@k`. -/
theorem fd6a_etd_mono_fdr_anti (ps1 ps2 : List RatQ) (k : Nat) (hk : 0 < k)
    (hlt : lt (etdAtK ps1 k) (etdAtK ps2 k)) :
    lt (shortlistFDR ps2 k hk) (shortlistFDR ps1 k hk) := by
  unfold shortlistFDR
  have hdiv : lt (divNat (etdAtK ps1 k) k hk) (divNat (etdAtK ps2 k) k hk) :=
    divNat_lt_divNat hlt k hk
  exact add_lt_add_of_le_of_lt (le_refl one) (neg_lt_neg hdiv)

/-- `FD6b` (Singleton-Rescue soundness): any shortlist containing a candidate `p ∈ ps.take k`
    with `p ≥ τ_max` is retained (`singletonRescueGate = true`), even if `ETD@k < τ_etd`. -/
theorem fd6b_singleton_rescue_sound (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ)
    (p : RatQ) (hmem : p ∈ ps.take k) (hge : le tauMax p) :
    singletonRescueGate ps k tauEtd tauMax = true := by
  unfold singletonRescueGate
  have hmax : le tauMax (maxListQ (ps.take k)) := le_trans hge (le_maxListQ (ps.take k) p hmem)
  have hb : leB tauMax (maxListQ (ps.take k)) = true := (leB_iff tauMax (maxListQ (ps.take k))).mpr hmax
  rw [hb, Bool.or_true]

/-- `FD6b` (Consensus retention soundness): any shortlist with `ETD@k ≥ τ_etd` is retained. -/
theorem fd6b_consensus_retain_sound (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ)
    (hetd : le tauEtd (etdAtK ps k)) :
    singletonRescueGate ps k tauEtd tauMax = true := by
  unfold singletonRescueGate
  have hb : leB tauEtd (etdAtK ps k) = true := (leB_iff tauEtd (etdAtK ps k)).mpr hetd
  rw [hb, Bool.true_or]

/-- `FD6b` (Diffuse-noise abstention): when `τ_max > 0`, `ETD@k < τ_etd`, and every top-`k`
    candidate satisfies `p < τ_max`, the 2D Pareto gate strictly abstains (`= false`). -/
theorem fd6b_diffuse_noise_abstain (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ)
    (htauMax : lt zero tauMax)
    (hetd : lt (etdAtK ps k) tauEtd)
    (hmax : ∀ p ∈ ps.take k, lt p tauMax) :
    singletonRescueGate ps k tauEtd tauMax = false := by
  unfold singletonRescueGate
  have h1 : leB tauEtd (etdAtK ps k) = false := by
    cases hb : leB tauEtd (etdAtK ps k)
    · rfl
    · exact False.elim (not_le_of_lt hetd ((leB_iff tauEtd (etdAtK ps k)).mp hb))
  have hmax_lt : lt (maxListQ (ps.take k)) tauMax := maxListQ_lt (ps.take k) tauMax htauMax hmax
  have h2 : leB tauMax (maxListQ (ps.take k)) = false := by
    cases hb : leB tauMax (maxListQ (ps.take k))
    · rfl
    · exact False.elim (not_le_of_lt hmax_lt ((leB_iff tauMax (maxListQ (ps.take k))).mp hb))
  rw [h1, h2]
  rfl

/-- Canonical `PINK1`-style narrow-specificity singleton witness (`p_1 = 34/100`, `p_2..p_10 = 1/100`). -/
def pink1Shortlist : List RatQ :=
  [mkPos 34 100 (by decide), mkPos 1 100 (by decide), mkPos 1 100 (by decide),
   mkPos 1 100 (by decide), mkPos 1 100 (by decide), mkPos 1 100 (by decide),
   mkPos 1 100 (by decide), mkPos 1 100 (by decide), mkPos 1 100 (by decide),
   mkPos 1 100 (by decide)]

/-- Constructive refutation of `BUG6a`: uncalibrated overconfident scores `[3/2, 6/5]` at `k = 2`
    yield `ETD@2 = 27/10 > 2` and invalid negative `FDR@2 = -7/20 < 0`. -/
theorem bug6a_uncalibrated_etd_exceeds_k :
    lt (ofNat 2) (etdAtK [mkPos 3 2 (by decide), mkPos 6 5 (by decide)] 2) ∧
    lt (shortlistFDR [mkPos 3 2 (by decide), mkPos 6 5 (by decide)] 2 (by decide)) zero := by
  decide

/-- Constructive refutation of `BUG6b`: a pure `ETD@10 ≥ 5/4` filter drops the `PINK1`-style
    singleton (`ETD@10 = 43/100 < 5/4`), whereas `singletonRescueGate` rescues it via `P_max ≥ 1/4`. -/
theorem bug6b_pure_etd_drops_singleton :
    lt (etdAtK pink1Shortlist 10) (mkPos 5 4 (by decide)) ∧
    leB (mkPos 5 4 (by decide)) (etdAtK pink1Shortlist 10) = false ∧
    singletonRescueGate pink1Shortlist 10 (mkPos 5 4 (by decide)) quarter = true := by
  decide

end FD6
end FDRCert
