import FDRCert.RatQ

/-!
# FDRCert.FD5_TVBallRIPr — TV-Ball Composite-Null RIPr & Supermartingale Closure (`arXiv:2611.02130`)

Pure-`Init` constructive formalization of Pillar 5 (`FD5a` + `FD5b`):
- `FD5a` (`Eqs. 2, 8, 10–13`, `Lem. 2.1`, `Thm. 2.2`): for any finite alphabet of size `d`,
  TV radius `ε_0 ∈ (0, 1)`, clipping thresholds `0 < a < 1 < b`, clipped `E_i ∈ [a, b]`, and
  alias-eliminated KKT complementarity `d_i^+ (b - E_i) = 0`, `d_i^- (E_i - a) = 0`,
  `∑ d_i^+ = ∑ d_i^- = ε_0`, `R_{U,i} - P_i = d_i^+ - d_i^-`, `∑ R_{U,i} E_i = 1`, proves:
  1. Exact `RIPr` normalization `∑ R_{U,i} = 1`;
  2. Exact total-variation boundary distance `D_TV(R_U, P) = ε_0` (`∑ |R_{U,i} - P_i| = 2 ε_0`);
  3. Exact center expectation `∑ P_i E_i = 1 - (b - a) ε_0`;
  4. Universal composite-null `e`-validity `∑ R_i E_i ≤ 1` for EVERY `R ∈ B_TV(P, ε_0)`.
- `FD5b` (`Thm. 2.5`, `Cor. 2.3`): convex-mixture closure of composite-null `e`-variables `E_0`
  and non-negative test supermartingale monotonicity `0 ≤ M_n ≤ M_0`.
- Refuted failure modes `BUG5a` (unclipped `U / P` breaching `E_R[E] ≤ 1` inside `B_TV(P, ε_0)`)
  and `BUG5b` (mismatched `(a, b)` violating `∑ d_i^+ = ∑ d_i^-` and breaking `∑ R_{U,i} = 1`).
-/

namespace FDRCert
namespace FD5

open RatQ

/-- Elementwise subtraction of two rational lists. -/
def zipSub : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => sub x y :: zipSub xs ys

/-- Elementwise addition of two rational lists. -/
def zipAdd : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => add x y :: zipAdd xs ys

/-- Scalar multiplication of a rational list. -/
def scaleQ (c : RatQ) : List RatQ → List RatQ
  | [] => []
  | x :: xs => mul c x :: scaleQ c xs

/-- Twice the total variation distance `∑ |r_i - p_i|`. -/
def tvL1 : List RatQ → List RatQ → RatQ
  | [], _ => zero
  | _, [] => zero
  | r :: rs, p :: ps => add (absQ (sub r p)) (tvL1 rs ps)

/-- Elementwise rational equivalence of two equal-length lists. -/
def listEqv : List RatQ → List RatQ → Prop
  | [], [] => True
  | x :: xs, y :: ys => eqv x y ∧ listEqv xs ys
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Pairwise upper KKT complementarity `d_i^+ * (b - E_i) = 0`. -/
def upperKKT (b : RatQ) : List RatQ → List RatQ → Prop
  | [], [] => True
  | d :: ds, e :: es => eqv (mul d (sub b e)) zero ∧ upperKKT b ds es
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Pairwise lower KKT complementarity `d_i^- * (E_i - a) = 0`. -/
def lowerKKT (a : RatQ) : List RatQ → List RatQ → Prop
  | [], [] => True
  | d :: ds, e :: es => eqv (mul d (sub e a)) zero ∧ lowerKKT a ds es
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Running product of sequential supermartingale expectation factors `M_0 * ∏ e_t`. -/
def martingaleChain (m0 : RatQ) : List RatQ → RatQ
  | [] => m0
  | e :: es => martingaleChain (mul m0 e) es

theorem sumQ_eqv_of_listEqv : ∀ {xs ys : List RatQ}, listEqv xs ys → eqv (sumQ xs) (sumQ ys)
  | [], [], _ => eqv_refl zero
  | _ :: _, _ :: _, ⟨hxy, hrest⟩ => add_eqv_add hxy (sumQ_eqv_of_listEqv hrest)

theorem dotQ_eqv_of_listEqv_left : ∀ {xs ys es : List RatQ},
    listEqv xs ys → eqv (dotQ xs es) (dotQ ys es)
  | [], [], _, _ => eqv_refl zero
  | _ :: _, _ :: _, [], _ => eqv_refl zero
  | _ :: _, _ :: _, e :: _, ⟨hxy, hrest⟩ =>
      add_eqv_add (mul_eqv_mul hxy (eqv_refl e)) (dotQ_eqv_of_listEqv_left hrest)

theorem sumQ_zipSub : ∀ (xs ys : List RatQ),
    xs.length = ys.length → eqv (sumQ (zipSub xs ys)) (sub (sumQ xs) (sumQ ys))
  | [], [], _ => (sub_self_eqv_zero zero).symm
  | x :: xs, y :: ys, hlen => by
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      unfold zipSub sumQ
      have ih := sumQ_zipSub xs ys hlen'
      exact eqv_trans (add_eqv_add (eqv_refl (sub x y)) ih)
                      (sub_add_rearr x y (sumQ xs) (sumQ ys)).symm

theorem dotQ_zipSub_left : ∀ (xs ys es : List RatQ),
    xs.length = ys.length → ys.length = es.length →
    eqv (dotQ (zipSub xs ys) es) (sub (dotQ xs es) (dotQ ys es))
  | [], [], [], _, _ => (sub_self_eqv_zero zero).symm
  | x :: xs, y :: ys, e :: es, h1, h2 => by
      have h1' : xs.length = ys.length := Nat.succ.inj h1
      have h2' : ys.length = es.length := Nat.succ.inj h2
      unfold zipSub dotQ
      have ih := dotQ_zipSub_left xs ys es h1' h2'
      exact eqv_trans (add_eqv_add (sub_mul_right x y e) ih)
                      (sub_add_rearr (mul x e) (mul y e) (dotQ xs es) (dotQ ys es)).symm

theorem dotQ_upperKKT_eq (b : RatQ) : ∀ (dp es : List RatQ),
    upperKKT b dp es → eqv (dotQ dp es) (mul b (sumQ dp))
  | [], [], _ => (mul_zero b).symm
  | d :: ds, e :: es, ⟨hk, hrest⟩ => by
      unfold dotQ sumQ
      have hsub0 : eqv (sub (mul d b) (mul d e)) zero :=
        eqv_trans (mul_sub_left d b e).symm hk
      have hde_eq_db : eqv (mul d e) (mul b d) := by
        have h1 : eqv (add (sub (mul d b) (mul d e)) (mul d e)) (add zero (mul d e)) :=
          add_eqv_add hsub0 (eqv_refl (mul d e))
        have h2 : eqv (mul d b) (mul d e) :=
          eqv_trans (sub_add_cancel (mul d b) (mul d e)).symm (eqv_trans h1 (zero_add _))
        exact eqv_trans h2.symm (mul_comm d b)
      have ih := dotQ_upperKKT_eq b ds es hrest
      exact eqv_trans (add_eqv_add hde_eq_db ih) (mul_add_left b d (sumQ ds)).symm

theorem dotQ_lowerKKT_eq (a : RatQ) : ∀ (dm es : List RatQ),
    lowerKKT a dm es → eqv (dotQ dm es) (mul a (sumQ dm))
  | [], [], _ => (mul_zero a).symm
  | d :: ds, e :: es, ⟨hk, hrest⟩ => by
      unfold dotQ sumQ
      have hsub0 : eqv (sub (mul d e) (mul d a)) zero :=
        eqv_trans (mul_sub_left d e a).symm hk
      have hde_eq_ad : eqv (mul d e) (mul a d) := by
        have h1 : eqv (add (sub (mul d e) (mul d a)) (mul d a)) (add zero (mul d a)) :=
          add_eqv_add hsub0 (eqv_refl (mul d a))
        have h2 : eqv (mul d e) (mul d a) :=
          eqv_trans (sub_add_cancel (mul d e) (mul d a)).symm (eqv_trans h1 (zero_add _))
        exact eqv_trans h2 (mul_comm d a)
      have ih := dotQ_lowerKKT_eq a ds es hrest
      exact eqv_trans (add_eqv_add hde_eq_ad ih) (mul_add_left a d (sumQ ds)).symm

/-- `FD5a` (Part 1 — Exact `RIPr` normalization): `R_U - P = d^+ - d^-`, `∑ P = 1`,
    and `∑ d^+ = ∑ d^- = ε_0` certify `∑ R_U = 1`. -/
theorem fd5a_ripr_normalization (rU p dp dm : List RatQ) (eps0 : RatQ)
    (hlenRP : rU.length = p.length) (hlenD : dp.length = dm.length)
    (hdiff : listEqv (zipSub rU p) (zipSub dp dm))
    (hpSum : eqv (sumQ p) one) (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0) :
    eqv (sumQ rU) one := by
  have h1 : eqv (sub (sumQ rU) (sumQ p)) (sub (sumQ dp) (sumQ dm)) :=
    eqv_trans (sumQ_zipSub rU p hlenRP).symm
      (eqv_trans (sumQ_eqv_of_listEqv hdiff) (sumQ_zipSub dp dm hlenD))
  have h2 : eqv (sub (sumQ dp) (sumQ dm)) zero :=
    eqv_trans (sub_eqv_sub hdpSum hdmSum) (sub_self_eqv_zero eps0)
  have h3 : eqv (sub (sumQ rU) (sumQ p)) zero := eqv_trans h1 h2
  have h4 : eqv (sumQ rU) (sumQ p) :=
    eqv_trans (sub_add_cancel (sumQ rU) (sumQ p)).symm
      (eqv_trans (add_eqv_add h3 (eqv_refl (sumQ p))) (zero_add (sumQ p)))
  exact eqv_trans h4 hpSum

/-- Helper: if `x = y` then `absQ x = absQ y`. -/
private theorem absQ_eqv {x y : RatQ} (h : eqv x y) : eqv (absQ x) (absQ y) := by
  unfold absQ
  cases hx : leB zero x <;> cases hy : leB zero y
  · simp only [eqv, neg, Bool.false_eq_true, ↓reduceIte, Int.neg_mul]; exact congrArg Neg.neg h
  · have hnx : ¬ le zero x := fun hz => by have ht := (leB_iff zero x).mpr hz; rw [hx] at ht; cases ht
    have hzy : le zero y := (leB_iff zero y).mp hy
    exact False.elim (hnx (le_of_eqv_right hzy h.symm))
  · have hny : ¬ le zero y := fun hz => by have ht := (leB_iff zero y).mpr hz; rw [hy] at ht; cases ht
    have hzx : le zero x := (leB_iff zero x).mp hx
    exact False.elim (hny (le_of_eqv_right hzx h))
  · exact h

/-- Helper: disjoint KKT supports (`dp ≥ 0`, `dm ≥ 0`, `dp*(b - e) = 0`, `dm*(e - a) = 0`, `a < b`)
    force `absQ (dp - dm) = dp + dm`. -/
private theorem kkt_disjoint_absQ (a b e dp dm : RatQ)
    (hab : lt a b) (hdp : le zero dp) (hdm : le zero dm)
    (hu : eqv (mul dp (sub b e)) zero) (hl : eqv (mul dm (sub e a)) zero) :
    eqv (absQ (sub dp dm)) (add dp dm) := by
  have hdp_zero_or_dm_zero : eqv dp zero ∨ eqv dm zero := by
    by_cases hdp_pos : (0 : Int) < dp.num
    · right
      have h1 : (dp.num * (sub b e).num) = 0 := (eqv_zero_iff (mul dp (sub b e))).mp hu
      have hbe_zero : (sub b e).num = 0 := by
        cases Int.mul_eq_zero.mp h1 with
        | inl h => exact False.elim (Int.ne_of_gt hdp_pos h)
        | inr h => exact h
      have hbe_eqv : eqv (sub b e) zero := (eqv_zero_iff (sub b e)).mpr hbe_zero
      have he_eq_b : eqv e b := by
        have hs := eqv_trans (sub_add_cancel b e).symm (eqv_trans (add_eqv_add hbe_eqv (eqv_refl e)) (zero_add e))
        exact hs.symm
      have hea_pos : lt zero (sub e a) :=
        (sub_pos_iff e a).mpr (lt_of_eqv_right hab he_eq_b.symm)
      have h2 : (dm.num * (sub e a).num) = 0 := (eqv_zero_iff (mul dm (sub e a))).mp hl
      have hdm_num0 : dm.num = 0 := by
        cases Int.mul_eq_zero.mp h2 with
        | inl h => exact h
        | inr h => exact False.elim (Int.ne_of_gt ((pos_iff (sub e a)).mp hea_pos) h)
      exact (eqv_zero_iff dm).mpr hdm_num0
    · left
      have hdp_le0 : dp.num ≤ 0 := Int.not_lt.mp hdp_pos
      have hdp_ge0 : 0 ≤ dp.num := (nonneg_iff dp).mp hdp
      exact (eqv_zero_iff dp).mpr (Int.le_antisymm hdp_le0 hdp_ge0)
  cases hdp_zero_or_dm_zero with
  | inl hdp0 =>
      have hsub_eq : eqv (sub dp dm) (neg dm) :=
        eqv_trans (sub_eqv_sub hdp0 (eqv_refl dm)) (zero_add (neg dm))
      have hadd_eq : eqv (add dp dm) dm :=
        eqv_trans (add_eqv_add hdp0 (eqv_refl dm)) (zero_add dm)
      have habs_neg : eqv (absQ (neg dm)) dm := by
        unfold absQ
        cases h : leB zero (neg dm)
        · simp [eqv, neg]
        · have h1 : le zero (neg dm) := (leB_iff zero (neg dm)).mp h
          have h2 : le dm zero := by
            have hn := neg_le_neg h1
            have hnn : eqv (neg (neg dm)) dm := by simp [eqv, neg]
            exact le_of_eqv_left hnn.symm (le_of_eqv_right hn (by rfl : eqv (neg zero) zero))
          have hdm0 : eqv dm zero := le_antisymm_eqv h2 hdm
          have hndm0 : eqv (neg dm) zero := by
            unfold eqv at hdm0 ⊢; simp only [neg, zero, ofInt, Int.zero_mul, Int.mul_one] at hdm0 ⊢
            rw [hdm0]; rfl
          exact eqv_trans hndm0 hdm0.symm
      exact eqv_trans (absQ_eqv hsub_eq) (eqv_trans habs_neg hadd_eq.symm)
  | inr hdm0 =>
      have hsub_eq : eqv (sub dp dm) dp :=
        eqv_trans (sub_eqv_sub (eqv_refl dp) hdm0) (sub_zero dp)
      have hadd_eq : eqv (add dp dm) dp :=
        eqv_trans (add_eqv_add (eqv_refl dp) hdm0) (add_zero dp)
      have habs_pos : eqv (absQ dp) dp := by
        unfold absQ
        have ht : leB zero dp = true := (leB_iff zero dp).mpr hdp
        rw [ht]
        exact eqv_refl dp
      exact eqv_trans (absQ_eqv hsub_eq) (eqv_trans habs_pos hadd_eq.symm)

private theorem tvL1_eq_sum_dp_dm (a b : RatQ) (hab : lt a b) :
    ∀ (rU p dp dm es : List RatQ),
      rU.length = p.length → dp.length = dm.length →
      listEqv (zipSub rU p) (zipSub dp dm) →
      (∀ x ∈ dp, le zero x) → (∀ y ∈ dm, le zero y) →
      upperKKT b dp es → lowerKKT a dm es →
      eqv (tvL1 rU p) (add (sumQ dp) (sumQ dm))
  | [], [], [], [], [], _, _, _, _, _, _, _ => (add_zero zero).symm
  | r :: rs, p :: ps, d1 :: d1s, d2 :: d2s, e :: es, h1, h2, ⟨hdeq, hrest⟩, hd1, hd2, ⟨hu, hur⟩, ⟨hl, hlr⟩ => by
      have h1' : rs.length = ps.length := Nat.succ.inj h1
      have h2' : d1s.length = d2s.length := Nat.succ.inj h2
      have hhd : eqv (absQ (sub r p)) (add d1 d2) :=
        eqv_trans (absQ_eqv hdeq)
          (kkt_disjoint_absQ a b e d1 d2 hab
            (hd1 d1 (List.mem_cons_self ..))
            (hd2 d2 (List.mem_cons_self ..)) hu hl)
      have ih := tvL1_eq_sum_dp_dm a b hab rs ps d1s d2s es h1' h2' hrest
        (fun x hx => hd1 x (List.mem_cons_of_mem d1 hx))
        (fun y hy => hd2 y (List.mem_cons_of_mem d2 hy)) hur hlr
      unfold tvL1 sumQ
      have hsum := add_eqv_add hhd ih
      have hrearr : eqv (add (add d1 d2) (add (sumQ d1s) (sumQ d2s)))
                        (add (add d1 (sumQ d1s)) (add d2 (sumQ d2s))) := by
        have e1 := add_assoc d1 d2 (add (sumQ d1s) (sumQ d2s))
        have e2 := add_eqv_add (eqv_refl d1) (add_assoc d2 (sumQ d1s) (sumQ d2s)).symm
        have e3 := add_eqv_add (eqv_refl d1) (add_eqv_add (add_comm d2 (sumQ d1s)) (eqv_refl (sumQ d2s)))
        have e4 := add_eqv_add (eqv_refl d1) (add_assoc (sumQ d1s) d2 (sumQ d2s))
        have e5 := (add_assoc d1 (sumQ d1s) (add d2 (sumQ d2s))).symm
        exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 e5)))
      exact eqv_trans hsum hrearr
  | [], _ :: _, _, _, _, h1, _, _, _, _, _, _ => by cases h1
  | _ :: _, [], _, _, _, h1, _, _, _, _, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, _, _, hdeq, _, _, _, _ => by cases hdeq
  | _ :: _, _ :: _, _ :: _, [], _, _, h2, _, _, _, _, _ => by cases h2
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hu, _ => by cases hu
  | [], [], _ :: _, _ :: _, _, _, _, hdeq, _, _, _, _ => by cases hdeq
  | [], [], [], _ :: _, _, _, h2, _, _, _, _, _ => by cases h2
  | [], [], _ :: _, [], _, _, h2, _, _, _, _, _ => by cases h2
  | [], [], [], [], _ :: _, _, _, _, _, _, hu, _ => by cases hu

/-- `FD5a` (Part 2 — Exact TV boundary distance): `∑ |R_{U,i} - P_i| = 2 ε_0`, hence
    `D_TV(R_U, P) = (1/2) ∑ |R_{U,i} - P_i| = ε_0`. -/
theorem fd5a_ripr_tv_distance_eq_eps0 (a b eps0 : RatQ) (rU p dp dm es : List RatQ)
    (hab : lt a b) (h1 : rU.length = p.length) (h2 : dp.length = dm.length)
    (hdiff : listEqv (zipSub rU p) (zipSub dp dm))
    (hdp_nn : ∀ x ∈ dp, le zero x) (hdm_nn : ∀ y ∈ dm, le zero y)
    (hu : upperKKT b dp es) (hl : lowerKKT a dm es)
    (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0) :
    eqv (tvL1 rU p) (mul two eps0) := by
  have htv := tvL1_eq_sum_dp_dm a b hab rU p dp dm es h1 h2 hdiff hdp_nn hdm_nn hu hl
  have htwo : eqv (add eps0 eps0) (mul two eps0) := by
    have e1 := add_eqv_add (one_mul eps0).symm (one_mul eps0).symm
    have e2 := (add_mul_right one one eps0).symm
    have e3 : eqv (add one one) two := by decide
    exact eqv_trans e1 (eqv_trans e2 (mul_eqv_mul e3 (eqv_refl eps0)))
  exact eqv_trans htv (eqv_trans (add_eqv_add hdpSum hdmSum) htwo)

/-- `FD5a` (Part 3 — Exact center expectation identity): `∑ P_i E_i = 1 - (b - a) ε_0`. -/
theorem fd5a_ripr_center_expectation (a b eps0 : RatQ) (rU p dp dm es : List RatQ)
    (h1 : rU.length = p.length) (h2 : p.length = es.length)
    (h3 : dp.length = dm.length) (h4 : dm.length = es.length)
    (hdiff : listEqv (zipSub rU p) (zipSub dp dm))
    (hu : upperKKT b dp es) (hl : lowerKKT a dm es)
    (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0)
    (hrU_one : eqv (dotQ rU es) one) :
    eqv (dotQ p es) (sub one (mul (sub b a) eps0)) := by
  have hd1 : eqv (sub (dotQ rU es) (dotQ p es)) (sub (dotQ dp es) (dotQ dm es)) :=
    eqv_trans (dotQ_zipSub_left rU p es h1 h2).symm
      (eqv_trans (dotQ_eqv_of_listEqv_left hdiff) (dotQ_zipSub_left dp dm es h3 h4))
  have hd2 : eqv (sub (dotQ dp es) (dotQ dm es)) (mul (sub b a) eps0) := by
    have eu := eqv_trans (dotQ_upperKKT_eq b dp es hu) (mul_eqv_mul (eqv_refl b) hdpSum)
    have el := eqv_trans (dotQ_lowerKKT_eq a dm es hl) (mul_eqv_mul (eqv_refl a) hdmSum)
    exact eqv_trans (sub_eqv_sub eu el) (sub_mul_right b a eps0).symm
  have hd3 : eqv (sub one (dotQ p es)) (mul (sub b a) eps0) :=
    eqv_trans (sub_eqv_sub hrU_one.symm (eqv_refl (dotQ p es))) (eqv_trans hd1 hd2)
  -- From 1 - E_P[E] = (b - a) eps0, deduce E_P[E] = 1 - (b - a) eps0
  have hsub := sub_eqv_sub (eqv_refl one) hd3
  exact eqv_trans (by
    simp only [eqv, sub, add, neg, Int.add_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
    have e1 : (dotQ p es).num * (one.den * (one.den * (dotQ p es).den)) =
              (dotQ p es).num * one.den * one.den * (dotQ p es).den := by
      rw [Int.mul_assoc (dotQ p es).num one.den one.den]
      rw [Int.mul_assoc (dotQ p es).num (one.den * one.den) (dotQ p es).den]
      rw [Int.mul_assoc one.den one.den (dotQ p es).den]
    have e2 : one.num * (one.den * (dotQ p es).den) * (dotQ p es).den =
              one.num * (dotQ p es).den * one.den * (dotQ p es).den := by
      rw [Int.mul_comm one.den (dotQ p es).den, ← Int.mul_assoc one.num (dotQ p es).den one.den]
    rw [e1, e2, ← Int.add_assoc, Int.add_right_neg, Int.zero_add] :
    eqv (dotQ p es) (sub one (sub one (dotQ p es)))) hsub

/-- `FD5a` (Part 4 — Universal `Thm. 2.2` composite-null `e`-validity): for EVERY alternative
    null `R ∈ B_TV(P, ε_0)` decomposed as `R - P = g^+ - g^-` with `g^+, g^- ≥ 0` and
    `∑ g^+ = ∑ g^- = δ ≤ ε_0`, clipped `E_i ∈ [a, b]` satisfies `∑ R_i E_i ≤ 1`. -/
theorem fd5a_composite_null_e_validity (a b eps0 delta : RatQ)
    (rU p r dp dm gp gm es : List RatQ)
    (hab : lt a b) (hde : le delta eps0)
    (h1 : rU.length = p.length) (h2 : p.length = es.length)
    (h3 : dp.length = dm.length) (h4 : dm.length = es.length)
    (h5 : r.length = p.length) (h6 : gp.length = gm.length) (h7 : gm.length = es.length)
    (hdiffU : listEqv (zipSub rU p) (zipSub dp dm))
    (hdiffR : listEqv (zipSub r p) (zipSub gp gm))
    (hu : upperKKT b dp es) (hl : lowerKKT a dm es)
    (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0)
    (hrU_one : eqv (dotQ rU es) one)
    (hgp_nn : ∀ x ∈ gp, le zero x) (hgm_nn : ∀ y ∈ gm, le zero y)
    (hgpSum : eqv (sumQ gp) delta) (hgmSum : eqv (sumQ gm) delta)
    (he_lo : ∀ e ∈ es, le a e) (he_hi : ∀ e ∈ es, le e b) :
    le (dotQ r es) one := by
  have hpE := fd5a_ripr_center_expectation a b eps0 rU p dp dm es h1 h2 h3 h4 hdiffU hu hl hdpSum hdmSum hrU_one
  have hgpLen : gp.length = es.length := h6.trans h7
  have hup : le (dotQ gp es) (mul b delta) :=
    le_of_eqv_right (dotQ_le_mul_sumQ gp es b hgpLen hgp_nn he_hi) (mul_eqv_mul (eqv_refl b) hgpSum)
  have hlo : le (mul a delta) (dotQ gm es) :=
    le_of_eqv_left (mul_eqv_mul (eqv_refl a) hgmSum).symm (dotQ_ge_mul_sumQ gm es a h7 hgm_nn he_lo)
  have hsub_le : le (sub (dotQ gp es) (dotQ gm es)) (mul (sub b a) delta) :=
    le_of_eqv_right (sub_le_sub hup hlo) (sub_mul_right b a delta).symm
  have hba_pos : le zero (sub b a) := le_of_lt ((sub_pos_iff b a).mpr hab)
  have hdel_le : le (mul (sub b a) delta) (mul (sub b a) eps0) :=
    mul_le_mul_of_nonneg_left hba_pos hde
  have hrp_diff : eqv (sub (dotQ r es) (dotQ p es)) (sub (dotQ gp es) (dotQ gm es)) :=
    eqv_trans (dotQ_zipSub_left r p es h5 h2).symm
      (eqv_trans (dotQ_eqv_of_listEqv_left hdiffR) (dotQ_zipSub_left gp gm es h6 h7))
  have hdiff_le : le (sub (dotQ r es) (dotQ p es)) (mul (sub b a) eps0) :=
    le_of_eqv_left hrp_diff (le_trans hsub_le hdel_le)
  have hadd := add_le_add hdiff_le (le_of_eqv hpE)
  have hlhs : eqv (add (sub (dotQ r es) (dotQ p es)) (dotQ p es)) (dotQ r es) :=
    sub_add_cancel (dotQ r es) (dotQ p es)
  have hrhs : eqv (add (mul (sub b a) eps0) (sub one (mul (sub b a) eps0))) one :=
    eqv_trans (add_comm _ _) (sub_add_cancel one (mul (sub b a) eps0))
  exact le_of_eqv_left hlhs.symm (le_of_eqv_right hadd hrhs)

/-- `FD5b` (`Cor. 2.3`): binary convex-mixture closure of composite-null `e`-variables `E_0`. -/
theorem fd5b_convex_mixture_closure (lam e1 e2 : RatQ)
    (hlam0 : le zero lam) (hlam1 : le lam one) (he1 : le e1 one) (he2 : le e2 one) :
    le (add (mul lam e1) (mul (sub one lam) e2)) one := by
  have h1ml : le zero (sub one lam) := (sub_nonneg_iff one lam).mpr hlam1
  have h1 : le (mul lam e1) lam := le_of_eqv_right (mul_le_mul_of_nonneg_left hlam0 he1) (mul_one lam)
  have h2 : le (mul (sub one lam) e2) (sub one lam) :=
    le_of_eqv_right (mul_le_mul_of_nonneg_left h1ml he2) (mul_one (sub one lam))
  have hsum := add_le_add h1 h2
  have hone : eqv (add lam (sub one lam)) one :=
    eqv_trans (add_comm lam (sub one lam)) (sub_add_cancel one lam)
  exact le_of_eqv_right hsum hone

/-- `FD5b` (`Cor. 2.3` finite list): arbitrary convex mixture of composite-null `e`-variables
    stays `≤ 1`. -/
theorem fd5b_convex_list_closure (ws es : List RatQ)
    (hlen : ws.length = es.length) (hw : ∀ w ∈ ws, le zero w)
    (hwsum : eqv (sumQ ws) one) (he : ∀ e ∈ es, le e one) :
    le (dotQ ws es) one := by
  have h1 := dotQ_le_mul_sumQ ws es one hlen hw he
  exact le_of_eqv_right h1 (eqv_trans (one_mul (sumQ ws)) hwsum)

/-- `FD5b` (`Thm. 2.5` step): non-negative test supermartingale monotonicity
    `0 ≤ M_{t-1} E_R[E_t] ≤ M_{t-1}`. -/
theorem fd5b_supermartingale_step (mPrev eExp : RatQ)
    (hm : le zero mPrev) (he0 : le zero eExp) (he1 : le eExp one) :
    le zero (mul mPrev eExp) ∧ le (mul mPrev eExp) mPrev :=
  ⟨mul_nonneg hm he0, le_of_eqv_right (mul_le_mul_of_nonneg_left hm he1) (mul_one mPrev)⟩

/-- `FD5b` (`Thm. 2.5` multi-step chain): finite product of composite-null `e`-expectations
    preserves `0 ≤ M_n ≤ M_0`. -/
theorem fd5b_supermartingale_chain :
    ∀ (m0 : RatQ) (es : List RatQ),
      le zero m0 →
      (∀ e ∈ es, le zero e ∧ le e one) →
      le zero (martingaleChain m0 es) ∧ le (martingaleChain m0 es) m0
  | m0, [], hm0, _ => ⟨hm0, le_refl m0⟩
  | m0, e :: es, hm0, hes => by
      have he := hes e (List.mem_cons_self ..)
      have hstep := fd5b_supermartingale_step m0 e hm0 he.1 he.2
      have ih := fd5b_supermartingale_chain (mul m0 e) es hstep.1
        (fun x hx => hes x (List.mem_cons_of_mem e hx))
      exact ⟨ih.1, le_trans ih.2 hstep.2⟩

/-- Constructive refutation of `BUG5a`: unclipped likelihood ratio `E = U / P = [8/5, 2/5]`
    satisfies `E_P[E] = 1` at `P = [1/2, 1/2]`, yet `R = [3/5, 2/5] ∈ B_TV(P, 1/10)` has
    `E_R[E] = 28/25 > 1`. -/
theorem bug5a_unclipped_lr_breaches_tv_ball :
    eqv (dotQ [half, half] [mkPos 8 5 (by decide), mkPos 2 5 (by decide)]) one ∧
    le (tvL1 [mkPos 3 5 (by decide), mkPos 2 5 (by decide)] [half, half]) (mul two tenth) ∧
    lt one (dotQ [mkPos 3 5 (by decide), mkPos 2 5 (by decide)] [mkPos 8 5 (by decide), mkPos 2 5 (by decide)]) := by
  decide

/-- Constructive refutation of `BUG5b`: mismatched thresholds yielding `∑ d^+ = 1/5 ≠ 1/10 = ∑ d^-`
    break `RIPr` normalization (`∑ R_U = 11/10 > 1`). -/
theorem bug5b_mismatched_ab_breaks_normalization :
    lt one (sumQ [mkPos 7 10 (by decide), mkPos 2 5 (by decide)]) := by
  decide

end FD5
end FDRCert
