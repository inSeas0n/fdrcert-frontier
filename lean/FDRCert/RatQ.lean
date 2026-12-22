/-!
# FDRCert.RatQ — Cleared-Denominator Exact Rational Arithmetic (Pure-Init)

Zero-Mathlib, zero-float, zero-`Classical.choice` exact rational arithmetic over `Int` with
strictly positive `Int` denominators (`0 < den`), decidable cleared-denominator comparison
predicates, exact `divPos`/`minQ`/`maxQ`/`absQ`/`harmonicQ`, and finite list/weighted-sum algebra.
All proofs depend strictly on `⊆ {propext, Quot.sound}` (0 `Classical.choice`, 0 `sorryAx`).
-/

namespace FDRCert

/-- Exact rational `num / den` with strictly positive denominator `0 < den`. -/
structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den
  deriving Repr

namespace RatQ

private theorem mul_rc (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem mul_swap23 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c, ← Int.mul_assoc]

def ofInt (z : Int) : RatQ := ⟨z, 1, by decide⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by decide⟩
def mkPos (n : Int) (d : Int) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def two : RatQ := ofInt 2
def half : RatQ := mkPos 1 2 (by decide)
def quarter : RatQ := mkPos 1 4 (by decide)
def fifth : RatQ := mkPos 1 5 (by decide)
def tenth : RatQ := mkPos 1 10 (by decide)
def twentieth : RatQ := mkPos 1 20 (by decide)

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ := mul a a

theorem natCast_pos_of_pos {d : Nat} (hd : 0 < d) : (0 : Int) < (d : Int) :=
  Int.ofNat_lt.mpr hd

def divNat (a : RatQ) (d : Nat) (hd : 0 < d) : RatQ :=
  ⟨a.num, a.den * (d : Int), Int.mul_pos a.den_pos (natCast_pos_of_pos hd)⟩

def invNat (d : Nat) (hd : 0 < d) : RatQ :=
  ⟨1, (d : Int), natCast_pos_of_pos hd⟩

def powQ (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul a (powQ a n)

/-- Cleared-denominator rational equivalence. -/
def eqv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

/-- Cleared-denominator rational non-strict inequality `a ≤ b`. -/
def le (a b : RatQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Cleared-denominator rational strict inequality `a < b`. -/
def lt (a b : RatQ) : Prop :=
  a.num * b.den < b.num * a.den

instance instDecidableEqv (a b : RatQ) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance instDecidableLe (a b : RatQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance instDecidableLt (a b : RatQ) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def eqvB (a b : RatQ) : Bool :=
  decide (a.num * b.den = b.num * a.den)

def leB (a b : RatQ) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def ltB (a b : RatQ) : Bool :=
  decide (a.num * b.den < b.num * a.den)

theorem eqvB_iff (a b : RatQ) : eqvB a b = true ↔ eqv a b := by
  simp [eqvB, eqv]

theorem leB_iff (a b : RatQ) : leB a b = true ↔ le a b := by
  simp [leB, le]

theorem ltB_iff (a b : RatQ) : ltB a b = true ↔ lt a b := by
  simp [ltB, lt]

theorem den_nonneg (a : RatQ) : (0 : Int) ≤ a.den :=
  Int.le_of_lt a.den_pos

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at hab hbc ⊢
  have h1 : (a.num * c.den) * b.den = (b.num * a.den) * c.den := by
    rw [mul_rc a.num c.den b.den, hab]
  have h2 : (c.num * a.den) * b.den = (b.num * a.den) * c.den := by
    rw [mul_rc c.num a.den b.den, ← hbc, mul_rc b.num c.den a.den]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.den_pos) (h1.trans h2.symm)

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_total (a b : RatQ) : le a b ∨ le b a :=
  Int.le_total (a.num * b.den) (b.num * a.den)

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b :=
  Int.le_of_eq h

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b :=
  Int.le_of_lt h

theorem not_le_of_lt {a b : RatQ} (h : lt a b) : ¬ le b a :=
  Int.not_le_of_gt h

theorem not_lt_of_le {a b : RatQ} (h : le a b) : ¬ lt b a :=
  Int.not_lt_of_ge h

theorem le_of_not_le {a b : RatQ} (h : ¬ le a b) : le b a := by
  cases le_total a b with
  | inl hab => exact False.elim (h hab)
  | inr hba => exact hba

theorem lt_of_not_le {a b : RatQ} (h : ¬ le a b) : lt b a :=
  Int.not_le.mp h

theorem le_antisymm_eqv {a b : RatQ} (h1 : le a b) (h2 : le b a) : eqv a b :=
  Int.le_antisymm h1 h2

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (den_nonneg a)
  rw [mul_rc b.num a.den c.den] at h1
  rw [mul_rc c.num b.den a.den] at h2
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [mul_rc a.num c.den b.den]
    exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_right h3 b.den_pos

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt at hab ⊢; unfold le at hbc
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (den_nonneg a)
  rw [mul_rc b.num a.den c.den] at h1
  rw [mul_rc c.num b.den a.den] at h2
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    rw [mul_rc a.num c.den b.den]
    exact Int.lt_of_lt_of_le h1 h2
  exact Int.lt_of_mul_lt_mul_right h3 (den_nonneg b)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le at hab; unfold lt at hbc ⊢
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.den_pos
  rw [mul_rc b.num a.den c.den] at h1
  rw [mul_rc c.num b.den a.den] at h2
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    rw [mul_rc a.num c.den b.den]
    exact Int.lt_of_le_of_lt h1 h2
  exact Int.lt_of_mul_lt_mul_right h3 (den_nonneg b)

theorem lt_trans {a b c : RatQ} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_of_eqv_left {a b c : RatQ} (hab : eqv a b) (hbc : le b c) : le a c :=
  le_trans (le_of_eqv hab) hbc

theorem le_of_eqv_right {a b c : RatQ} (hab : le a b) (hbc : eqv b c) : le a c :=
  le_trans hab (le_of_eqv hbc)

theorem lt_of_eqv_left {a b c : RatQ} (hab : eqv a b) (hbc : lt b c) : lt a c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc

theorem lt_of_eqv_right {a b c : RatQ} (hab : lt a b) (hbc : eqv b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

theorem nonneg_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  simp [le, zero, ofInt]

theorem pos_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  simp [lt, zero, ofInt]

theorem eqv_zero_iff (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  simp [eqv, zero, ofInt]

theorem add_comm (a b : RatQ) : eqv (add a b) (add b a) := by
  simp only [eqv, add]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem mul_comm (a b : RatQ) : eqv (mul a b) (mul b a) := by
  simp only [eqv, mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem add_zero (a : RatQ) : eqv (add a zero) a := by
  simp [eqv, add, zero, ofInt]

theorem zero_add (a : RatQ) : eqv (add zero a) a := by
  simp [eqv, add, zero, ofInt]

theorem mul_one (a : RatQ) : eqv (mul a one) a := by
  simp [eqv, mul, one, ofInt]

theorem one_mul (a : RatQ) : eqv (mul one a) a := by
  simp [eqv, mul, one, ofInt]

theorem mul_zero (a : RatQ) : eqv (mul a zero) zero := by
  simp [eqv, mul, zero, ofInt]

theorem zero_mul (a : RatQ) : eqv (mul zero a) zero := by
  simp [eqv, mul, zero, ofInt]

theorem add_assoc (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  simp only [eqv, add, Int.add_mul]
  have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
      a.num * (b.den * c.den) * (a.den * b.den * c.den) := by
    rw [Int.mul_assoc a.num b.den c.den, Int.mul_assoc a.den b.den c.den]
  have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
      b.num * c.den * a.den * (a.den * b.den * c.den) := by
    rw [mul_rc b.num a.den c.den, Int.mul_assoc a.den b.den c.den]
  have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
      c.num * b.den * a.den * (a.den * b.den * c.den) := by
    rw [Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den,
        Int.mul_comm b.den a.den, Int.mul_assoc a.den b.den c.den]
  rw [e1, e2, e3, Int.add_assoc]

theorem sub_add_cancel (a b : RatQ) : eqv (add (sub a b) b) a := by
  simp only [eqv, add, sub, neg, Int.add_mul, Int.neg_mul]
  have e1 : a.num * b.den * b.den * a.den = a.num * (a.den * b.den * b.den) := by
    rw [Int.mul_assoc a.num b.den b.den, mul_rc a.num (b.den * b.den) a.den,
        Int.mul_assoc a.num a.den (b.den * b.den), Int.mul_assoc a.den b.den b.den]
  have e2 : b.num * a.den * b.den * a.den = b.num * (a.den * b.den) * a.den := by
    rw [Int.mul_assoc b.num a.den b.den]
  rw [e1, e2, Int.add_assoc, Int.add_left_neg, Int.add_zero]

theorem add_sub_cancel (a b : RatQ) : eqv (sub (add a b) b) a := by
  simp only [eqv, sub, add, neg, Int.add_mul, Int.neg_mul]
  have e1 : a.num * b.den * b.den * a.den = a.num * (a.den * b.den * b.den) := by
    rw [Int.mul_assoc a.num b.den b.den, mul_rc a.num (b.den * b.den) a.den,
        Int.mul_assoc a.num a.den (b.den * b.den), Int.mul_assoc a.den b.den b.den]
  have e2 : b.num * a.den * b.den * a.den = b.num * (a.den * b.den) * a.den := by
    rw [Int.mul_assoc b.num a.den b.den]
  rw [e1, e2, Int.add_assoc, Int.add_right_neg, Int.add_zero]

theorem sub_add_rearr (a b c d : RatQ) :
    eqv (sub (add a c) (add b d)) (add (sub a b) (sub c d)) := by
  simp only [eqv, sub, add, neg, Int.add_mul, Int.neg_mul, Int.neg_add]
  have hd : a.den * b.den * (c.den * d.den) = a.den * c.den * (b.den * d.den) :=
    mul_swap23 a.den b.den c.den d.den
  have e1 : a.num * c.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) =
      a.num * b.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) := by
    rw [hd]; rw [Int.mul_assoc a.num c.den, Int.mul_assoc a.num b.den]
    have hbd : c.den * (b.den * d.den) = b.den * (c.den * d.den) := Int.mul_left_comm c.den b.den d.den
    rw [hbd]
  have e2 : c.num * a.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) =
      c.num * d.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) := by
    rw [hd]; rw [Int.mul_assoc c.num a.den, Int.mul_assoc c.num d.den]
    have h1 : a.den * (b.den * d.den) = d.den * (a.den * b.den) := by
      rw [Int.mul_comm b.den d.den, Int.mul_left_comm a.den d.den b.den]
    rw [h1]
  have e3 : b.num * d.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) =
      b.num * a.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) := by
    rw [hd]; rw [Int.mul_assoc b.num d.den, Int.mul_assoc b.num a.den]
    have h1 : d.den * (a.den * c.den) = a.den * (c.den * d.den) := by
      rw [Int.mul_left_comm d.den a.den c.den, Int.mul_comm d.den c.den]
    rw [h1]
  have e4 : d.num * b.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) =
      d.num * c.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) := by
    rw [hd]; rw [Int.mul_assoc d.num b.den, Int.mul_assoc d.num c.den]
    have h1 : b.den * (a.den * c.den) = c.den * (a.den * b.den) := by
      rw [Int.mul_comm a.den c.den, Int.mul_left_comm b.den c.den a.den, Int.mul_comm b.den a.den]
    rw [h1]
  rw [e1, e2, e3, e4]
  rw [Int.add_assoc, Int.add_left_comm (c.num * d.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)))
      (-(b.num * a.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)))),
      ← Int.add_assoc, ← Int.add_assoc]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le at hab hcd ⊢
  simp only [add, Int.add_mul]
  have h1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg c) (den_nonneg d))
  have h2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (den_nonneg a) (den_nonneg b))
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) :=
    mul_swap23 a.num c.den b.den d.den
  have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
    rw [mul_swap23 b.num d.den a.den c.den, Int.mul_comm d.den c.den]
  have e3 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
    rw [Int.mul_comm b.den d.den, mul_swap23 c.num a.den d.den b.den]
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
    rw [Int.mul_comm a.den c.den, mul_swap23 d.num b.den c.den a.den, Int.mul_comm b.den a.den]
  rw [e1, e2, e3, e4]
  exact Int.add_le_add h1 h2

theorem add_eqv_add {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (add a c) (add b d) :=
  le_antisymm_eqv (add_le_add (le_of_eqv hab) (le_of_eqv hcd))
                  (add_le_add (le_of_eqv hab.symm) (le_of_eqv hcd.symm))

theorem add_lt_add_of_le_of_lt {a b c d : RatQ} (hab : le a b) (hcd : lt c d) :
    lt (add a c) (add b d) := by
  unfold le at hab; unfold lt at hcd ⊢
  simp only [add, Int.add_mul]
  have h1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg c) (den_nonneg d))
  have h2 : (c.num * d.den) * (a.den * b.den) < (d.num * c.den) * (a.den * b.den) :=
    Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos a.den_pos b.den_pos)
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) :=
    mul_swap23 a.num c.den b.den d.den
  have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
    rw [mul_swap23 b.num d.den a.den c.den, Int.mul_comm d.den c.den]
  have e3 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
    rw [Int.mul_comm b.den d.den, mul_swap23 c.num a.den d.den b.den]
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
    rw [Int.mul_comm a.den c.den, mul_swap23 d.num b.den c.den a.den, Int.mul_comm b.den a.den]
  rw [e1, e2, e3, e4]
  exact Int.add_lt_add_of_le_of_lt h1 h2

theorem add_lt_add_of_lt_of_le {a b c d : RatQ} (hab : lt a b) (hcd : le c d) :
    lt (add a c) (add b d) :=
  lt_of_eqv_left (add_comm a c) (lt_of_eqv_right (add_lt_add_of_le_of_lt hcd hab) (add_comm d b))

theorem neg_le_neg {a b : RatQ} (h : le a b) : le (neg b) (neg a) := by
  unfold le at h ⊢
  simp only [neg, Int.neg_mul]
  exact Int.neg_le_neg h

theorem neg_lt_neg {a b : RatQ} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt at h ⊢
  simp only [neg, Int.neg_mul]
  exact Int.neg_lt_neg h

theorem sub_le_sub {a b c d : RatQ} (hab : le a b) (hdc : le d c) :
    le (sub a c) (sub b d) :=
  add_le_add hab (neg_le_neg hdc)

theorem sub_lt_sub_of_lt_of_le {a b c d : RatQ} (hab : lt a b) (hdc : le d c) :
    lt (sub a c) (sub b d) :=
  add_lt_add_of_lt_of_le hab (neg_le_neg hdc)

theorem sub_eqv_sub {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (sub a c) (sub b d) := by
  have hn : eqv (neg c) (neg d) := by
    unfold eqv at hcd ⊢
    simp only [neg, Int.neg_mul]
    exact congrArg Neg.neg hcd
  exact add_eqv_add hab hn

theorem sub_nonneg_iff (a b : RatQ) : le zero (sub a b) ↔ le b a := by
  simp only [le, zero, ofInt, sub, add, neg, Int.zero_mul, Int.neg_mul, Int.mul_one]
  rw [← Int.sub_eq_add_neg, Int.sub_nonneg]

theorem sub_pos_iff (a b : RatQ) : lt zero (sub a b) ↔ lt b a := by
  simp only [lt, zero, ofInt, sub, add, neg, Int.zero_mul, Int.neg_mul, Int.mul_one]
  rw [← Int.sub_eq_add_neg, Int.sub_pos]

theorem sub_self_eqv_zero (a : RatQ) : eqv (sub a a) zero := by
  simp only [eqv, sub, add, neg, zero, ofInt, Int.neg_mul, Int.zero_mul, Int.mul_one]
  exact Int.add_right_neg _

theorem sub_zero (a : RatQ) : eqv (sub a zero) a := by
  simp [eqv, sub, add, neg, zero, ofInt]

theorem le_iff_sub_le_sub_right (a b c : RatQ) : le a b ↔ le (sub a c) (sub b c) := by
  constructor
  · intro h; exact sub_le_sub h (le_refl c)
  · intro h
    have h1 := add_le_add h (le_refl c)
    exact le_of_eqv_left (sub_add_cancel a c).symm (le_of_eqv_right h1 (sub_add_cancel b c))

theorem lt_iff_sub_lt_sub_right (a b c : RatQ) : lt a b ↔ lt (sub a c) (sub b c) := by
  constructor
  · intro h; exact sub_lt_sub_of_lt_of_le h (le_refl c)
  · intro h
    have h1 := add_lt_add_of_lt_of_le h (le_refl c)
    exact lt_of_eqv_left (sub_add_cancel a c).symm (lt_of_eqv_right h1 (sub_add_cancel b c))

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  rw [nonneg_iff] at hc
  unfold le at hab ⊢
  unfold mul
  have h1 : c.num * (a.num * b.den) ≤ c.num * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hc
  have h2 : (c.num * (a.num * b.den)) * c.den ≤ (c.num * (b.num * a.den)) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (den_nonneg c)
  have e1 : c.num * a.num * (c.den * b.den) = (c.num * (a.num * b.den)) * c.den := by
    rw [Int.mul_comm c.den b.den, ← Int.mul_assoc (c.num * a.num) b.den c.den, Int.mul_assoc c.num a.num b.den]
  have e2 : c.num * b.num * (c.den * a.den) = (c.num * (b.num * a.den)) * c.den := by
    rw [Int.mul_comm c.den a.den, ← Int.mul_assoc (c.num * b.num) a.den c.den, Int.mul_assoc c.num b.num a.den]
  rw [e1, e2]
  exact h2

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul a c) (mul b c) :=
  le_of_eqv_left (mul_comm a c) (le_of_eqv_right (mul_le_mul_of_nonneg_left hc hab) (mul_comm c b))

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul c a) (mul c b) := by
  rw [pos_iff] at hc
  unfold lt at hab ⊢
  unfold mul
  have h1 : c.num * (a.num * b.den) < c.num * (b.num * a.den) :=
    Int.mul_lt_mul_of_pos_left hab hc
  have h2 : (c.num * (a.num * b.den)) * c.den < (c.num * (b.num * a.den)) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 c.den_pos
  have e1 : c.num * a.num * (c.den * b.den) = (c.num * (a.num * b.den)) * c.den := by
    rw [Int.mul_comm c.den b.den, ← Int.mul_assoc (c.num * a.num) b.den c.den, Int.mul_assoc c.num a.num b.den]
  have e2 : c.num * b.num * (c.den * a.den) = (c.num * (b.num * a.den)) * c.den := by
    rw [Int.mul_comm c.den a.den, ← Int.mul_assoc (c.num * b.num) a.den c.den, Int.mul_assoc c.num b.num a.den]
  rw [e1, e2]
  exact h2

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul a c) (mul b c) :=
  lt_of_eqv_left (mul_comm a c) (lt_of_eqv_right (mul_lt_mul_of_pos_left hc hab) (mul_comm c b))

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [nonneg_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [pos_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem le_of_mul_le_mul_right_pos {a b c : RatQ} (hc : lt zero c) (h : le (mul a c) (mul b c)) :
    le a b := by
  rw [pos_iff] at hc
  unfold le at h ⊢
  unfold mul at h
  have hpos : (0 : Int) < c.num * c.den := Int.mul_pos hc c.den_pos
  rw [mul_swap23 a.num c.num b.den c.den, mul_swap23 b.num c.num a.den c.den] at h
  exact Int.le_of_mul_le_mul_right h hpos

theorem lt_of_mul_lt_mul_right_pos {a b c : RatQ} (hc : lt zero c) (h : lt (mul a c) (mul b c)) :
    lt a b := by
  rw [pos_iff] at hc
  unfold lt at h ⊢
  unfold mul at h
  have hpos : (0 : Int) < c.num * c.den := Int.mul_pos hc c.den_pos
  rw [mul_swap23 a.num c.num b.den c.den, mul_swap23 b.num c.num a.den c.den] at h
  exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hpos)

theorem mul_eqv_mul {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (mul a c) (mul b d) := by
  unfold eqv at hab hcd ⊢
  unfold mul
  rw [mul_swap23 a.num c.num b.den d.den, hab, hcd, ← mul_swap23 b.num d.num a.den c.den]

theorem mul_assoc (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  simp only [eqv, mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem add_mul_right (a b c : RatQ) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  simp only [eqv, mul, add, Int.add_mul]
  have e1 : a.num * b.den * c.num * (a.den * c.den * (b.den * c.den)) =
      a.num * c.num * (b.den * c.den) * (a.den * b.den * c.den) := by
    rw [mul_rc a.num b.den c.num, Int.mul_assoc (a.num * c.num) b.den]
    rw [Int.mul_assoc (a.num * c.num) (b.den * c.den)]
    congr 1
    rw [Int.mul_comm (a.den * c.den) (b.den * c.den),
        ← Int.mul_assoc b.den (b.den * c.den) (a.den * c.den),
        Int.mul_comm b.den (b.den * c.den),
        Int.mul_assoc (b.den * c.den) b.den (a.den * c.den),
        ← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den]
  have e2 : b.num * a.den * c.num * (a.den * c.den * (b.den * c.den)) =
      b.num * c.num * (a.den * c.den) * (a.den * b.den * c.den) := by
    rw [mul_rc b.num a.den c.num, Int.mul_assoc (b.num * c.num) a.den]
    rw [Int.mul_assoc (b.num * c.num) (a.den * c.den)]
    congr 1
    rw [Int.mul_left_comm a.den (a.den * c.den) (b.den * c.den)]
    congr 1
    rw [← Int.mul_assoc a.den b.den c.den]
  rw [e1, e2]

theorem mul_add_left (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) :=
  eqv_trans (mul_comm a (add b c))
    (eqv_trans (add_mul_right b c a) (add_eqv_add (mul_comm b a) (mul_comm c a)))

theorem sub_mul_right (a b c : RatQ) : eqv (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
  have h := add_mul_right a (neg b) c
  have hneg : eqv (mul (neg b) c) (neg (mul b c)) := by
    simp only [eqv, mul, neg, Int.neg_mul]
  exact eqv_trans h (add_eqv_add (eqv_refl _) hneg)

theorem mul_sub_left (a b c : RatQ) : eqv (mul a (sub b c)) (sub (mul a b) (mul a c)) := by
  have h := mul_add_left a b (neg c)
  have hneg : eqv (mul a (neg c)) (neg (mul a c)) := by
    simp only [eqv, mul, neg, Int.mul_neg]
  exact eqv_trans h (add_eqv_add (eqv_refl _) hneg)

theorem ofNat_nonneg (n : Nat) : le zero (ofNat n) := by
  simp only [le, zero, ofInt, ofNat, Int.mul_one]
  exact Int.natCast_nonneg n

theorem ofNat_pos {n : Nat} (hn : 0 < n) : lt zero (ofNat n) := by
  simp only [lt, zero, ofInt, ofNat, Int.mul_one]
  exact Int.ofNat_lt.mpr hn

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : le (ofNat m) (ofNat n) := by
  simp only [le, ofNat, Int.mul_one]
  exact Int.ofNat_le.mpr h

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : lt (ofNat m) (ofNat n) := by
  simp only [lt, ofNat, Int.mul_one]
  exact Int.ofNat_lt.mpr h

theorem ofNat_add (m n : Nat) : eqv (ofNat (m + n)) (add (ofNat m) (ofNat n)) := by
  simp only [eqv, ofNat, add, Int.mul_one, Int.natCast_add]

theorem ofNat_mul (m n : Nat) : eqv (ofNat (m * n)) (mul (ofNat m) (ofNat n)) := by
  simp only [eqv, ofNat, mul, Int.mul_one, Int.natCast_mul]

/-- Exact division `a / b` by a strictly positive rational `b > 0`. -/
def divPos (a b : RatQ) (hb : lt zero b) : RatQ :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.den_pos ((pos_iff b).mp hb)⟩

theorem mul_divPos_cancel (a b : RatQ) (hb : lt zero b) : eqv (mul (divPos a b hb) b) a := by
  unfold eqv mul divPos
  simp only
  rw [Int.mul_assoc a.num b.den b.num, Int.mul_comm b.den b.num, ← Int.mul_assoc a.num b.num b.den]
  rw [mul_rc (a.num * b.num) b.den a.den]
  rw [Int.mul_assoc a.num b.num a.den, Int.mul_comm b.num a.den, ← Int.mul_assoc a.num a.den b.num]
  rw [Int.mul_assoc a.num a.den b.num, Int.mul_assoc a.num (a.den * b.num) b.den]

theorem divPos_mul_cancel (a b : RatQ) (hb : lt zero b) : eqv (mul b (divPos a b hb)) a :=
  eqv_trans (mul_comm b (divPos a b hb)) (mul_divPos_cancel a b hb)

theorem divPos_le_iff {a b c : RatQ} (hb : lt zero b) : le (divPos a b hb) c ↔ le a (mul c b) := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hb) h
    exact le_of_eqv_left (mul_divPos_cancel a b hb).symm h1
  · intro h
    have h1 : le (mul (divPos a b hb) b) (mul c b) :=
      le_of_eqv_left (mul_divPos_cancel a b hb) h
    exact le_of_mul_le_mul_right_pos hb h1

theorem le_divPos_iff {a b c : RatQ} (hb : lt zero b) : le c (divPos a b hb) ↔ le (mul c b) a := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hb) h
    exact le_of_eqv_right h1 (mul_divPos_cancel a b hb)
  · intro h
    have h1 : le (mul c b) (mul (divPos a b hb) b) :=
      le_of_eqv_right h (mul_divPos_cancel a b hb).symm
    exact le_of_mul_le_mul_right_pos hb h1

theorem divPos_lt_iff {a b c : RatQ} (hb : lt zero b) : lt (divPos a b hb) c ↔ lt a (mul c b) := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right hb h
    exact lt_of_eqv_left (mul_divPos_cancel a b hb).symm h1
  · intro h
    have h1 : lt (mul (divPos a b hb) b) (mul c b) :=
      lt_of_eqv_left (mul_divPos_cancel a b hb) h
    exact lt_of_mul_lt_mul_right_pos hb h1

theorem lt_divPos_iff {a b c : RatQ} (hb : lt zero b) : lt c (divPos a b hb) ↔ lt (mul c b) a := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right hb h
    exact lt_of_eqv_right h1 (mul_divPos_cancel a b hb)
  · intro h
    have h1 : lt (mul c b) (mul (divPos a b hb) b) :=
      lt_of_eqv_right h (mul_divPos_cancel a b hb).symm
    exact lt_of_mul_lt_mul_right_pos hb h1

theorem divPos_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (divPos a b hb) :=
  (lt_divPos_iff hb).mpr (lt_of_eqv_left (zero_mul b) ha)

theorem divPos_nonneg {a b : RatQ} (ha : le zero a) (hb : lt zero b) : le zero (divPos a b hb) :=
  (le_divPos_iff hb).mpr (le_of_eqv_left (zero_mul b) ha)

/-- Exact minimum and maximum of two rationals. -/
def minQ (a b : RatQ) : RatQ :=
  if leB a b then a else b

def maxQ (a b : RatQ) : RatQ :=
  if leB a b then b else a

def absQ (a : RatQ) : RatQ :=
  if leB zero a then a else neg a

theorem minQ_le_left (a b : RatQ) : le (minQ a b) a := by
  unfold minQ
  cases h : leB a b
  · have hnot : ¬ le a b := fun hab => by
      have ht := (leB_iff a b).mpr hab; rw [h] at ht; cases ht
    exact le_of_not_le hnot
  · exact le_refl a

theorem minQ_le_right (a b : RatQ) : le (minQ a b) b := by
  unfold minQ
  cases h : leB a b
  · exact le_refl b
  · exact (leB_iff a b).mp h

theorem le_minQ {c a b : RatQ} (ha : le c a) (hb : le c b) : le c (minQ a b) := by
  unfold minQ
  cases leB a b
  · exact hb
  · exact ha

theorem le_maxQ_left (a b : RatQ) : le a (maxQ a b) := by
  unfold maxQ
  cases h : leB a b
  · exact le_refl a
  · exact (leB_iff a b).mp h

theorem le_maxQ_right (a b : RatQ) : le b (maxQ a b) := by
  unfold maxQ
  cases h : leB a b
  · have hnot : ¬ le a b := fun hab => by
      have ht := (leB_iff a b).mpr hab; rw [h] at ht; cases ht
    exact le_of_not_le hnot
  · exact le_refl b

theorem maxQ_le {a b c : RatQ} (ha : le a c) (hb : le b c) : le (maxQ a b) c := by
  unfold maxQ
  cases leB a b
  · exact ha
  · exact hb

theorem maxQ_lt {a b c : RatQ} (ha : lt a c) (hb : lt b c) : lt (maxQ a b) c := by
  unfold maxQ
  cases leB a b
  · exact ha
  · exact hb

theorem maxQ_eqv_left {a b : RatQ} (h : le b a) : eqv (maxQ a b) a :=
  le_antisymm_eqv (maxQ_le (le_refl a) h) (le_maxQ_left a b)

theorem maxQ_eqv_right {a b : RatQ} (h : le a b) : eqv (maxQ a b) b :=
  le_antisymm_eqv (maxQ_le h (le_refl b)) (le_maxQ_right a b)

theorem le_absQ (a : RatQ) : le a (absQ a) := by
  unfold absQ
  cases h : leB zero a
  · have hnot : ¬ le zero a := fun hz => by
      have ht := (leB_iff zero a).mpr hz; rw [h] at ht; cases ht
    have hneg : le a zero := le_of_not_le hnot
    have hnn : le zero (neg a) := by
      have hn := neg_le_neg hneg
      exact le_of_eqv_left (by rfl : eqv zero (neg zero)) hn
    exact le_trans hneg hnn
  · exact le_refl a

theorem neg_le_absQ (a : RatQ) : le (neg a) (absQ a) := by
  unfold absQ
  cases h : leB zero a
  · exact le_refl (neg a)
  · have hz : le zero a := (leB_iff zero a).mp h
    have hn : le (neg a) zero := le_of_eqv_right (neg_le_neg hz) (by rfl : eqv (neg zero) zero)
    exact le_trans hn hz

theorem powQ_nonneg {a : RatQ} (ha : le zero a) : ∀ n : Nat, le zero (powQ a n)
  | 0 => by unfold powQ one le zero ofInt; decide
  | n + 1 => mul_nonneg ha (powQ_nonneg ha n)

theorem powQ_pos {a : RatQ} (ha : lt zero a) : ∀ n : Nat, lt zero (powQ a n)
  | 0 => by unfold powQ one lt zero ofInt; decide
  | n + 1 => mul_pos ha (powQ_pos ha n)

theorem powQ_le_one {a : RatQ} (ha0 : le zero a) (ha1 : le a one) : ∀ n : Nat, le (powQ a n) one
  | 0 => le_refl one
  | n + 1 => by
      have ih := powQ_le_one ha0 ha1 n
      have h1 : le (mul a (powQ a n)) (mul a one) := mul_le_mul_of_nonneg_left ha0 ih
      have h2 : le (mul a one) one := le_of_eqv_left (mul_one a) ha1
      exact le_trans h1 h2

theorem powQ_succ_le_of_le_one {a : RatQ} (ha0 : le zero a) (ha1 : le a one) (n : Nat) :
    le (powQ a (n + 1)) (powQ a n) := by
  have hp : le zero (powQ a n) := powQ_nonneg ha0 n
  have h1 : le (mul a (powQ a n)) (mul one (powQ a n)) := mul_le_mul_of_nonneg_right hp ha1
  exact le_of_eqv_right h1 (one_mul (powQ a n))

theorem powQ_antitone_of_le_one {a : RatQ} (ha0 : le zero a) (ha1 : le a one) :
    ∀ {m n : Nat}, m ≤ n → le (powQ a n) (powQ a m)
  | _, _, h => by
      induction h with
      | refl => exact le_refl _
      | step _ ih => exact le_trans (powQ_succ_le_of_le_one ha0 ha1 _) ih

/-- Exact harmonic number `H_n = ∑_{k=1}^n 1/k`. -/
def harmonicQ : Nat → RatQ
  | 0 => zero
  | n + 1 => add (harmonicQ n) (invNat (n + 1) (Nat.succ_pos n))

theorem invNat_pos (d : Nat) (hd : 0 < d) : lt zero (invNat d hd) := by
  simp [lt, zero, ofInt, invNat]

theorem harmonicQ_step_le (n : Nat) : le (harmonicQ n) (harmonicQ (n + 1)) := by
  change le (harmonicQ n) (add (harmonicQ n) (invNat (n + 1) (Nat.succ_pos n)))
  have hpos : le zero (invNat (n + 1) (Nat.succ_pos n)) := le_of_lt (invNat_pos (n + 1) (Nat.succ_pos n))
  exact le_of_eqv_left (add_zero (harmonicQ n)).symm (add_le_add (le_refl (harmonicQ n)) hpos)

theorem harmonicQ_mono : ∀ {a b : Nat}, a ≤ b → le (harmonicQ a) (harmonicQ b)
  | _, _, h => by
      induction h with
      | refl => exact le_refl _
      | step _ ih => exact le_trans ih (harmonicQ_step_le _)

/-- Exact sum of a list of rationals. -/
def sumQ : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (sumQ xs)

/-- Exact dot product / weighted sum of two rational lists. -/
def dotQ : List RatQ → List RatQ → RatQ
  | [], _ => zero
  | _, [] => zero
  | x :: xs, y :: ys => add (mul x y) (dotQ xs ys)

theorem sumQ_nonneg : ∀ (xs : List RatQ), (∀ x ∈ xs, le zero x) → le zero (sumQ xs)
  | [], _ => le_refl zero
  | x :: xs, h => by
      have hx : le zero x := h x (List.mem_cons_self ..)
      have hxs : le zero (sumQ xs) := sumQ_nonneg xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hadd := add_le_add hx hxs
      exact le_of_eqv_left (add_zero zero).symm hadd

theorem sumQ_append : ∀ (xs ys : List RatQ), eqv (sumQ (xs ++ ys)) (add (sumQ xs) (sumQ ys))
  | [], ys => (zero_add (sumQ ys)).symm
  | x :: xs, ys => by
      simp only [List.cons_append, sumQ]
      exact eqv_trans (add_eqv_add (eqv_refl x) (sumQ_append xs ys)) (add_assoc x (sumQ xs) (sumQ ys)).symm

theorem dotQ_append : ∀ (xs1 xs2 ys1 ys2 : List RatQ),
    xs1.length = ys1.length →
    eqv (dotQ (xs1 ++ xs2) (ys1 ++ ys2)) (add (dotQ xs1 ys1) (dotQ xs2 ys2))
  | [], xs2, [], ys2, _ => (zero_add (dotQ xs2 ys2)).symm
  | x :: xs1, xs2, y :: ys1, ys2, hlen => by
      simp only [List.cons_append, dotQ]
      have hlen' : xs1.length = ys1.length := Nat.succ.inj hlen
      exact eqv_trans (add_eqv_add (eqv_refl _) (dotQ_append xs1 xs2 ys1 ys2 hlen'))
                      (add_assoc (mul x y) (dotQ xs1 ys1) (dotQ xs2 ys2)).symm

theorem sumQ_le_sumQ_map {α : Type} (f g : α → RatQ) :
    ∀ (xs : List α), (∀ x ∈ xs, le (f x) (g x)) → le (sumQ (xs.map f)) (sumQ (xs.map g))
  | [], _ => le_refl zero
  | x :: xs, h => by
      simp only [List.map_cons, sumQ]
      have hx := h x (List.mem_cons_self ..)
      have hxs := sumQ_le_sumQ_map f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      exact add_le_add hx hxs

theorem sumQ_map_mul_right (t : RatQ) :
    ∀ (xs : List RatQ), eqv (sumQ (xs.map (fun x => mul x t))) (mul (sumQ xs) t)
  | [] => (zero_mul t).symm
  | x :: xs => by
      simp only [List.map_cons, sumQ]
      exact eqv_trans (add_eqv_add (eqv_refl _) (sumQ_map_mul_right t xs))
                      (add_mul_right x (sumQ xs) t).symm

theorem sumQ_const_le :
    ∀ (xs : List RatQ) (c : RatQ), (∀ x ∈ xs, le x c) → le (sumQ xs) (mul (ofNat xs.length) c)
  | [], c, _ => le_of_eqv (zero_mul c).symm
  | x :: xs, c, h => by
      have hx : le x c := h x (List.mem_cons_self ..)
      have hxs : le (sumQ xs) (mul (ofNat xs.length) c) :=
        sumQ_const_le xs c (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hsum : le (add x (sumQ xs)) (add c (mul (ofNat xs.length) c)) := add_le_add hx hxs
      have hr : eqv (add c (mul (ofNat xs.length) c)) (mul (ofNat (xs.length + 1)) c) := by
        have h1 : eqv (add (mul one c) (mul (ofNat xs.length) c)) (mul (add one (ofNat xs.length)) c) :=
          (add_mul_right one (ofNat xs.length) c).symm
        have h2 : eqv (add one (ofNat xs.length)) (ofNat (xs.length + 1)) := by
          have hadd := (ofNat_add 1 xs.length).symm
          have hcomm : 1 + xs.length = xs.length + 1 := Nat.add_comm 1 xs.length
          rw [hcomm] at hadd
          exact hadd
        exact eqv_trans (add_eqv_add (one_mul c).symm (eqv_refl _)) (eqv_trans h1 (mul_eqv_mul h2 (eqv_refl c)))
      exact le_of_eqv_right hsum hr

theorem dotQ_ge_mul_sumQ :
    ∀ (ws vs : List RatQ) (g : RatQ),
      ws.length = vs.length →
      (∀ w ∈ ws, le zero w) →
      (∀ v ∈ vs, le g v) →
      le (mul g (sumQ ws)) (dotQ ws vs)
  | [], [], _, _, _, _ => by
      unfold sumQ dotQ
      exact le_of_eqv (mul_zero _)
  | w :: ws, v :: vs, g, hlen, hw, hv => by
      have hw0 : le zero w := hw w (List.mem_cons_self ..)
      have hv0 : le g v := hv v (List.mem_cons_self ..)
      have hlen' : ws.length = vs.length := Nat.succ.inj hlen
      have ih := dotQ_ge_mul_sumQ ws vs g hlen'
        (fun x hx => hw x (List.mem_cons_of_mem w hx))
        (fun y hy => hv y (List.mem_cons_of_mem v hy))
      have hhead : le (mul g w) (mul w v) :=
        le_of_eqv_left (mul_comm g w) (mul_le_mul_of_nonneg_left hw0 hv0)
      have hsum : le (add (mul g w) (mul g (sumQ ws))) (add (mul w v) (dotQ ws vs)) :=
        add_le_add hhead ih
      exact le_of_eqv_left (mul_add_left g w (sumQ ws)) hsum

theorem dotQ_le_mul_sumQ :
    ∀ (ws vs : List RatQ) (g : RatQ),
      ws.length = vs.length →
      (∀ w ∈ ws, le zero w) →
      (∀ v ∈ vs, le v g) →
      le (dotQ ws vs) (mul g (sumQ ws))
  | [], [], _, _, _, _ => by
      unfold sumQ dotQ
      exact le_of_eqv (mul_zero _).symm
  | w :: ws, v :: vs, g, hlen, hw, hv => by
      have hw0 : le zero w := hw w (List.mem_cons_self ..)
      have hv0 : le v g := hv v (List.mem_cons_self ..)
      have hlen' : ws.length = vs.length := Nat.succ.inj hlen
      have ih := dotQ_le_mul_sumQ ws vs g hlen'
        (fun x hx => hw x (List.mem_cons_of_mem w hx))
        (fun y hy => hv y (List.mem_cons_of_mem v hy))
      have hhead : le (mul w v) (mul g w) :=
        le_of_eqv_right (mul_le_mul_of_nonneg_left hw0 hv0) (mul_comm w g)
      have hsum : le (add (mul w v) (dotQ ws vs)) (add (mul g w) (mul g (sumQ ws))) :=
        add_le_add hhead ih
      exact le_of_eqv_right hsum (mul_add_left g w (sumQ ws)).symm

/-- Canonical reduced `"num/den"` string representation for golden-vector parity. -/
def toCanonicalString (q : RatQ) : String :=
  let dNat := q.den.toNat
  let g := Nat.gcd q.num.natAbs dNat
  let gInt : Int := if g == 0 then 1 else (g : Int)
  let nRed := q.num / gInt
  let dRed := q.den / gInt
  s!"{nRed}/{dRed}"

theorem divNat_eqv_divPos (a : RatQ) (d : Nat) (hd : 0 < d) :
    eqv (divNat a d hd) (divPos a (ofNat d) (ofNat_pos hd)) := by
  simp only [eqv, divNat, divPos, ofNat, Int.mul_one]

theorem mul_divNat_cancel (a : RatQ) (d : Nat) (hd : 0 < d) :
    eqv (mul (divNat a d hd) (ofNat d)) a :=
  eqv_trans (mul_eqv_mul (divNat_eqv_divPos a d hd) (eqv_refl (ofNat d)))
            (mul_divPos_cancel a (ofNat d) (ofNat_pos hd))

theorem divNat_le_iff {a b : RatQ} {d : Nat} (hd : 0 < d) :
    le (divNat a d hd) b ↔ le a (mul b (ofNat d)) := by
  constructor
  · intro h
    exact (divPos_le_iff (ofNat_pos hd)).mp (le_of_eqv_left (divNat_eqv_divPos a d hd).symm h)
  · intro h
    exact le_of_eqv_left (divNat_eqv_divPos a d hd) ((divPos_le_iff (ofNat_pos hd)).mpr h)

theorem le_divNat_iff {a b : RatQ} {d : Nat} (hd : 0 < d) :
    le b (divNat a d hd) ↔ le (mul b (ofNat d)) a := by
  constructor
  · intro h
    exact (le_divPos_iff (ofNat_pos hd)).mp (le_of_eqv_right h (divNat_eqv_divPos a d hd))
  · intro h
    exact le_of_eqv_right ((le_divPos_iff (ofNat_pos hd)).mpr h) (divNat_eqv_divPos a d hd).symm

theorem divNat_lt_iff {a b : RatQ} {d : Nat} (hd : 0 < d) :
    lt (divNat a d hd) b ↔ lt a (mul b (ofNat d)) := by
  constructor
  · intro h
    exact (divPos_lt_iff (ofNat_pos hd)).mp (lt_of_eqv_left (divNat_eqv_divPos a d hd).symm h)
  · intro h
    exact lt_of_eqv_left (divNat_eqv_divPos a d hd) ((divPos_lt_iff (ofNat_pos hd)).mpr h)

theorem lt_divNat_iff {a b : RatQ} {d : Nat} (hd : 0 < d) :
    lt b (divNat a d hd) ↔ lt (mul b (ofNat d)) a := by
  constructor
  · intro h
    exact (lt_divPos_iff (ofNat_pos hd)).mp (lt_of_eqv_right h (divNat_eqv_divPos a d hd))
  · intro h
    exact lt_of_eqv_right ((lt_divPos_iff (ofNat_pos hd)).mpr h) (divNat_eqv_divPos a d hd).symm

theorem divNat_nonneg {a : RatQ} (ha : le zero a) (d : Nat) (hd : 0 < d) :
    le zero (divNat a d hd) :=
  (le_divNat_iff hd).mpr (le_of_eqv_left (zero_mul (ofNat d)) ha)

theorem divNat_pos {a : RatQ} (ha : lt zero a) (d : Nat) (hd : 0 < d) :
    lt zero (divNat a d hd) :=
  (lt_divNat_iff hd).mpr (lt_of_eqv_left (zero_mul (ofNat d)) ha)

theorem divNat_le_divNat {a b : RatQ} (hab : le a b) (d : Nat) (hd : 0 < d) :
    le (divNat a d hd) (divNat b d hd) :=
  (divNat_le_iff hd).mpr (le_of_eqv_right hab (mul_divNat_cancel b d hd).symm)

theorem divNat_lt_divNat {a b : RatQ} (hab : lt a b) (d : Nat) (hd : 0 < d) :
    lt (divNat a d hd) (divNat b d hd) :=
  (divNat_lt_iff hd).mpr (lt_of_eqv_right hab (mul_divNat_cancel b d hd).symm)

theorem divNat_eqv_divNat {a b : RatQ} (hab : eqv a b) (d : Nat) (hd : 0 < d) :
    eqv (divNat a d hd) (divNat b d hd) :=
  le_antisymm_eqv (divNat_le_divNat (le_of_eqv hab) d hd)
                  (divNat_le_divNat (le_of_eqv hab.symm) d hd)

theorem neg_add_eqv (a b : RatQ) : eqv (neg (add a b)) (add (neg a) (neg b)) := by
  simp only [eqv, neg, add, Int.neg_add, Int.neg_mul]

theorem neg_neg_eqv (a : RatQ) : eqv (neg (neg a)) a := by
  simp [eqv, neg]

theorem absQ_le_iff (a b : RatQ) : le (absQ a) b ↔ (le a b ∧ le (neg a) b) := by
  constructor
  · intro h
    exact ⟨le_trans (le_absQ a) h, le_trans (neg_le_absQ a) h⟩
  · intro ⟨h1, h2⟩
    unfold absQ
    cases leB zero a
    · exact h2
    · exact h1

theorem absQ_eqv_of_eqv {x y : RatQ} (h : eqv x y) : eqv (absQ x) (absQ y) := by
  have hneg : eqv (neg x) (neg y) := by
    unfold eqv at h ⊢
    simp only [neg, Int.neg_mul]
    exact congrArg Neg.neg h
  exact le_antisymm_eqv
    ((absQ_le_iff x (absQ y)).mpr ⟨le_of_eqv_left h (le_absQ y), le_of_eqv_left hneg (neg_le_absQ y)⟩)
    ((absQ_le_iff y (absQ x)).mpr ⟨le_of_eqv_left h.symm (le_absQ x), le_of_eqv_left hneg.symm (neg_le_absQ x)⟩)

theorem absQ_neg (a : RatQ) : eqv (absQ (neg a)) (absQ a) := by
  exact le_antisymm_eqv
    ((absQ_le_iff (neg a) (absQ a)).mpr
      ⟨neg_le_absQ a, le_of_eqv_left (neg_neg_eqv a) (le_absQ a)⟩)
    ((absQ_le_iff a (absQ (neg a))).mpr
      ⟨le_of_eqv_left (neg_neg_eqv a).symm (neg_le_absQ (neg a)), le_absQ (neg a)⟩)

theorem absQ_add_le (a b : RatQ) : le (absQ (add a b)) (add (absQ a) (absQ b)) := by
  apply (absQ_le_iff (add a b) (add (absQ a) (absQ b))).mpr
  constructor
  · exact add_le_add (le_absQ a) (le_absQ b)
  · exact le_of_eqv_left (neg_add_eqv a b) (add_le_add (neg_le_absQ a) (neg_le_absQ b))

theorem absQ_sub_le (a b : RatQ) : le (absQ (sub a b)) (add (absQ a) (absQ b)) :=
  le_of_eqv_right (absQ_add_le a (neg b)) (add_eqv_add (eqv_refl (absQ a)) (absQ_neg b))

end RatQ
end FDRCert
