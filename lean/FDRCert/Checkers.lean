import FDRCert.RatQ
import FDRCert.FD1_WeightedBHCert
import FDRCert.FD2_CompoundSL
import FDRCert.FD3_OrderedFallback
import FDRCert.FD4_PCarvingSelection
import FDRCert.FD5_TVBallRIPr
import FDRCert.FD6_ShortlistETDPareto
import FDRCert.FD7_PriorOddsAndSoftRerank
import FDRCert.FD8_BenjaminiBogomolovFDR

/-!
# FDRCert.Checkers — Executable Decidable Checkers, Soundness & 80 Golden Vectors (Pure-Init)

Defines executable `Bool` certificate verifiers for all 16 sub-pillars (`FD1a`–`FD8b`),
proves their exact soundness theorems (`verifyFD1_sound`–`verifyFD8_sound` and compositional
`verifyFDRCertPipeline_sound`), and embeds 80 kernel-checked positive, boundary, and bug-witness
golden vectors (`goldenVectors`) with exact residual evaluation for 4-way cross-language parity.
-/

namespace FDRCert
namespace Checkers

open RatQ
open FD1
open FD2
open FD3
open FD4
open FD5
open FD6
open FD7
open FD8

/-! ### Generic List Boolean Predicates & Reflection Lemmas -/

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

theorem allB_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), allB p xs = true ↔ ∀ x ∈ xs, p x = true
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | x :: xs => by
      simp only [allB, Bool.and_eq_true]
      constructor
      · intro ⟨hx, hxs⟩ y hy
        cases hy with
        | head => exact hx
        | tail _ htail => exact (allB_iff p xs).mp hxs y htail
      · intro h
        exact ⟨h x (List.mem_cons_self ..),
               (allB_iff p xs).mpr (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

def listEqvB : List RatQ → List RatQ → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqvB x y && listEqvB xs ys
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem listEqvB_iff : ∀ (xs ys : List RatQ), listEqvB xs ys = true ↔ listEqv xs ys
  | [], [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | x :: xs, y :: ys => by
      simp only [listEqvB, listEqv, Bool.and_eq_true, eqvB_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (listEqvB_iff xs ys).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (listEqvB_iff xs ys).mpr h2⟩⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => False.elim h⟩

def upperKKTB (b : RatQ) : List RatQ → List RatQ → Bool
  | [], [] => true
  | d :: ds, e :: es => eqvB (mul d (sub b e)) zero && upperKKTB b ds es
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem upperKKTB_iff (b : RatQ) :
    ∀ (ds es : List RatQ), upperKKTB b ds es = true ↔ upperKKT b ds es
  | [], [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | d :: ds, e :: es => by
      simp only [upperKKTB, upperKKT, Bool.and_eq_true, eqvB_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (upperKKTB_iff b ds es).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (upperKKTB_iff b ds es).mpr h2⟩⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => False.elim h⟩

def lowerKKTB (a : RatQ) : List RatQ → List RatQ → Bool
  | [], [] => true
  | d :: ds, e :: es => eqvB (mul d (sub e a)) zero && lowerKKTB a ds es
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem lowerKKTB_iff (a : RatQ) :
    ∀ (ds es : List RatQ), lowerKKTB a ds es = true ↔ lowerKKT a ds es
  | [], [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | d :: ds, e :: es => by
      simp only [lowerKKTB, lowerKKT, Bool.and_eq_true, eqvB_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (lowerKKTB_iff a ds es).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (lowerKKTB_iff a ds es).mpr h2⟩⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => False.elim h⟩

/-! ### Certificate Structures -/

structure FD1aCert where
  c : RatQ
  fw : RatQ
  f0 : RatQ
  q0 : RatQ
  beta : RatQ
  q : RatQ
  deriving Repr

structure FD1bCert where
  m : Nat
  alpha : RatQ
  ws : List RatQ
  ratios : List RatQ
  q0 : RatQ
  qr : RatQ
  beta : RatQ
  delta : RatQ
  deriving Repr

structure FD1Cert where
  fd1a : FD1aCert
  fd1b : FD1bCert
  deriving Repr

structure FD2aCert where
  m : Nat
  t : RatQ
  es : List RatQ
  deriving Repr

structure FD2bCert where
  m : Nat
  r : Nat
  j : Nat
  b : Nat
  alpha : RatQ
  pr : RatQ
  pj : RatQ
  gamma : RatQ
  gamma0 : RatQ
  deriving Repr

structure FD2Cert where
  fd2a : FD2aCert
  fd2b : FD2bCert
  deriving Repr

structure FD3aCert where
  m : Nat
  i : Nat
  r : Nat
  alpha : RatQ
  deriving Repr

structure FD3bCert where
  alpha : RatQ
  ws : List RatQ
  ds : List Bool
  m : Nat
  i : Nat
  level : RatQ
  deriving Repr

structure FD3Cert where
  fd3a : FD3aCert
  fd3b : FD3bCert
  deriving Repr

structure FD4aCert where
  alpha : RatQ
  b : RatQ
  eps : RatQ
  iTot : RatQ
  deriving Repr

structure FD4bCert where
  nuPre : List RatQ
  nuSuf : List RatQ
  fPre : List RatQ
  fSuf : List RatQ
  alpha : RatQ
  deriving Repr

structure FD4Cert where
  fd4a : FD4aCert
  fd4b : FD4bCert
  deriving Repr

structure FD5aCert where
  a : RatQ
  b : RatQ
  eps0 : RatQ
  delta : RatQ
  rU : List RatQ
  p : List RatQ
  r : List RatQ
  dp : List RatQ
  dm : List RatQ
  gp : List RatQ
  gm : List RatQ
  es : List RatQ
  deriving Repr

structure FD5bCert where
  lam : RatQ
  e1 : RatQ
  e2 : RatQ
  m0 : RatQ
  es : List RatQ
  deriving Repr

structure FD5Cert where
  fd5a : FD5aCert
  fd5b : FD5bCert
  deriving Repr

structure FD6aCert where
  ps : List RatQ
  k : Nat
  deriving Repr

structure FD6bCert where
  ps : List RatQ
  k : Nat
  tauEtd : RatQ
  tauMax : RatQ
  expectedRetain : Bool
  deriving Repr

structure FD6Cert where
  fd6a : FD6aCert
  fd6b : FD6bCert
  deriving Repr

structure FD7aCert where
  p1 : RatQ
  p2 : RatQ
  r : RatQ
  rank : Nat
  kSrc : Nat
  kTgt : Nat
  deriving Repr

structure FD7bCert where
  b1 : RatQ
  b2 : RatQ
  d1 : RatQ
  d2 : RatQ
  bound : RatQ
  deriving Repr

structure FD7Cert where
  fd7a : FD7aCert
  fd7b : FD7bCert
  deriving Repr

structure FD8aCert where
  q : RatQ
  rSel : Nat
  mFam : Nat
  deriving Repr

structure FD8bCert where
  q : RatQ
  rSel : Nat
  mFam : Nat
  famErrs : List RatQ
  deriving Repr

structure FD8Cert where
  fd8a : FD8aCert
  fd8b : FD8bCert
  deriving Repr

structure FDRCertPipelineCert where
  fd1 : FD1Cert
  fd2 : FD2Cert
  fd3 : FD3Cert
  fd4 : FD4Cert
  fd5 : FD5Cert
  fd6 : FD6Cert
  fd7 : FD7Cert
  fd8 : FD8Cert
  deriving Repr

/-! ### Executable Bool Checkers -/

def verifyFD1a (x : FD1aCert) : Bool :=
  leB zero x.c && leB x.c one &&
  leB zero x.fw && leB x.fw one &&
  leB zero x.f0 && leB x.f0 x.q0 &&
  ltB zero x.beta && ltB x.beta x.q && ltB x.q one &&
  eqvB (mul x.q0 (sub one x.beta)) (sub x.q x.beta) &&
  (leB x.fw x.q || leB x.c x.beta)

def verifyFD1b (x : FD1bCert) : Bool :=
  decide (0 < x.m) &&
  ltB zero x.alpha &&
  allB (fun w => leB zero w) x.ws &&
  eqvB (sumQ x.ws) (ofNat x.m) &&
  allB (fun r => leB (mul (ofNat x.m) r) (mul x.alpha (ofNat x.ratios.length))) x.ratios &&
  leB (absQ (sub x.q0 x.qr)) x.delta &&
  leB x.qr x.beta

def verifyFD1 (x : FD1Cert) : Bool :=
  verifyFD1a x.fd1a && verifyFD1b x.fd1b

def verifyFD2a (x : FD2aCert) : Bool :=
  decide (0 < x.m) &&
  leB zero x.t && leB x.t one &&
  allB (fun e => leB zero e) x.es &&
  leB (sumQ x.es) (ofNat x.m)

def verifyFD2b (x : FD2bCert) : Bool :=
  decide (0 < x.m) &&
  decide (x.r < x.j) &&
  decide (1 ≤ x.b) &&
  ltB zero x.alpha && ltB x.alpha one &&
  leB zero x.gamma && ltB x.gamma x.gamma0 && ltB x.gamma0 one &&
  ltB (slObjective x.pr x.alpha x.r x.m) (slObjective x.pj x.alpha x.j x.m) &&
  ltB (mul (ofNat x.b) (mul (sub one x.gamma) (sub one x.gamma0))) (sub x.gamma0 x.gamma)

def verifyFD2 (x : FD2Cert) : Bool :=
  verifyFD2a x.fd2a && verifyFD2b x.fd2b

def verifyFD3a (x : FD3aCert) : Bool :=
  decide (2 ≤ x.m) &&
  decide (1 ≤ x.i) &&
  decide (x.i < x.m) &&
  decide (x.r + 1 ≤ x.i) &&
  ltB zero x.alpha && ltB x.alpha one

def verifyFD3b (x : FD3bCert) : Bool :=
  leB zero x.alpha &&
  decide (x.ws.length = x.ds.length) &&
  allB (fun w => leB zero w) x.ws &&
  eqvB (sumQ x.ws) one &&
  decide (1 ≤ x.i) &&
  decide (x.i ≤ x.m) &&
  leB zero x.level

def verifyFD3 (x : FD3Cert) : Bool :=
  verifyFD3a x.fd3a && verifyFD3b x.fd3b

def verifyFD4a (x : FD4aCert) : Bool :=
  ltB zero x.alpha && ltB x.alpha one &&
  ltB zero x.b && leB x.b one &&
  leB zero x.eps && leB x.eps one &&
  leB zero x.iTot

def verifyFD4b (x : FD4bCert) : Bool :=
  decide (x.nuPre.length = x.fPre.length) &&
  decide (x.nuSuf.length = x.fSuf.length) &&
  allB (fun w => leB zero w) x.nuPre &&
  allB (fun w => leB zero w) x.nuSuf &&
  allB (fun f => leB zero f) (x.fPre ++ x.fSuf) &&
  isNonDecreasingB (x.fPre ++ x.fSuf) &&
  ltB zero (sumQ (x.nuPre ++ x.nuSuf)) &&
  leB (sumQ x.nuPre) (mul x.alpha (sumQ (x.nuPre ++ x.nuSuf)))

def verifyFD4 (x : FD4Cert) : Bool :=
  verifyFD4a x.fd4a && verifyFD4b x.fd4b

def verifyFD5a (x : FD5aCert) : Bool :=
  ltB zero x.a && ltB x.a one && ltB one x.b &&
  ltB zero x.eps0 && ltB x.eps0 one &&
  leB zero x.delta && leB x.delta x.eps0 &&
  decide (x.rU.length = x.p.length) &&
  decide (x.p.length = x.es.length) &&
  decide (x.dp.length = x.dm.length) &&
  decide (x.dm.length = x.es.length) &&
  decide (x.r.length = x.p.length) &&
  decide (x.gp.length = x.gm.length) &&
  decide (x.gm.length = x.es.length) &&
  listEqvB (zipSub x.rU x.p) (zipSub x.dp x.dm) &&
  listEqvB (zipSub x.r x.p) (zipSub x.gp x.gm) &&
  upperKKTB x.b x.dp x.es &&
  lowerKKTB x.a x.dm x.es &&
  allB (fun d => leB zero d) x.dp &&
  allB (fun d => leB zero d) x.dm &&
  allB (fun g => leB zero g) x.gp &&
  allB (fun g => leB zero g) x.gm &&
  eqvB (sumQ x.p) one &&
  eqvB (sumQ x.dp) x.eps0 &&
  eqvB (sumQ x.dm) x.eps0 &&
  eqvB (sumQ x.gp) x.delta &&
  eqvB (sumQ x.gm) x.delta &&
  eqvB (dotQ x.rU x.es) one &&
  allB (fun e => leB x.a e && leB e x.b) x.es

def verifyFD5b (x : FD5bCert) : Bool :=
  leB zero x.lam && leB x.lam one &&
  leB x.e1 one && leB x.e2 one &&
  leB zero x.m0 &&
  allB (fun e => leB zero e && leB e one) x.es

def verifyFD5 (x : FD5Cert) : Bool :=
  verifyFD5a x.fd5a && verifyFD5b x.fd5b

def verifyFD6a (x : FD6aCert) : Bool :=
  decide (0 < x.k) &&
  allB (fun p => leB zero p && leB p one) x.ps

def verifyFD6b (x : FD6bCert) : Bool :=
  decide (0 < x.k) &&
  ltB zero x.tauMax &&
  leB x.tauMax x.tauEtd &&
  leB x.tauEtd (ofNat x.k) &&
  allB (fun p => leB zero p && leB p one) x.ps &&
  (singletonRescueGate x.ps x.k x.tauEtd x.tauMax == x.expectedRetain)

def verifyFD6 (x : FD6Cert) : Bool :=
  verifyFD6a x.fd6a && verifyFD6b x.fd6b

def verifyFD7a (x : FD7aCert) : Bool :=
  leB zero x.p1 && leB x.p1 one &&
  leB zero x.p2 && leB x.p2 one &&
  ltB x.p1 x.p2 &&
  ltB zero x.r &&
  decide (1 < x.kSrc) &&
  decide (1 ≤ x.kTgt) &&
  decide (x.kTgt ≤ x.kSrc) &&
  decide (1 ≤ x.rank) &&
  decide (x.rank ≤ x.kSrc)

def verifyFD7b (x : FD7bCert) : Bool :=
  leB zero x.bound &&
  leB (absQ x.d1) x.bound &&
  leB (absQ x.d2) x.bound

def verifyFD7 (x : FD7Cert) : Bool :=
  verifyFD7a x.fd7a && verifyFD7b x.fd7b

def verifyFD8a (x : FD8aCert) : Bool :=
  ltB zero x.q && ltB x.q one &&
  decide (1 ≤ x.rSel) &&
  decide (x.rSel ≤ x.mFam)

def verifyFD8b (x : FD8bCert) : Bool :=
  ltB zero x.q && ltB x.q one &&
  decide (1 ≤ x.rSel) &&
  decide (x.rSel ≤ x.mFam) &&
  decide (x.famErrs.length ≤ x.rSel) &&
  allB (fun f => leB zero f && leB (mul f (ofNat x.mFam)) (mul x.q (ofNat x.rSel))) x.famErrs

def verifyFD8 (x : FD8Cert) : Bool :=
  verifyFD8a x.fd8a && verifyFD8b x.fd8b

def verifyFDRCertPipeline (p : FDRCertPipelineCert) : Bool :=
  verifyFD1 p.fd1 && verifyFD2 p.fd2 && verifyFD3 p.fd3 && verifyFD4 p.fd4 &&
  verifyFD5 p.fd5 && verifyFD6 p.fd6 && verifyFD7 p.fd7 && verifyFD8 p.fd8

/-! ### Checker Soundness Theorems -/

theorem verifyFD1a_sound (x : FD1aCert) (h : verifyFD1a x = true) :
    eqv (add x.q0 (mul (sub one x.q0) x.beta)) x.q ∧
    le (mixtureRisk x.c x.fw x.f0) x.q := by
  unfold verifyFD1a at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, leB_iff, ltB_iff, eqvB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, _⟩, hfw1⟩, _⟩, hf0⟩, hb0⟩, hbq⟩, hq1⟩, hcal⟩, hbr⟩
  exact ⟨fd1a_calibration_identity x.q x.beta x.q0 hcal,
         fd1a_certified_two_branch_fdr x.c x.fw x.f0 x.q0 x.beta x.q hc0 hc1 hfw1 hf0 hb0 hbq hq1 hcal hbr⟩

theorem verifyFD1b_sound (x : FD1bCert) (h : verifyFD1b x = true) :
    weightBudgetValid x.ws x.m ∧
    le (mul (ofNat x.m) (sumQ x.ratios)) (mul x.alpha (ofNat (x.ratios.length * x.ratios.length))) ∧
    le x.q0 (add x.beta x.delta) := by
  unfold verifyFD1b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff, eqvB_iff, allB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hws⟩, hsum⟩, hrat⟩, htv⟩, hqr⟩
  exact ⟨⟨hws, hsum⟩,
         fd1b_self_consistent_weighted_sum x.m x.alpha x.ratios hrat,
         fd1b_tv_boundary_margin x.q0 x.qr x.beta x.delta htv hqr⟩

theorem verifyFD1_sound (x : FD1Cert) (h : verifyFD1 x = true) :
    le (mixtureRisk x.fd1a.c x.fd1a.fw x.fd1a.f0) x.fd1a.q ∧
    weightBudgetValid x.fd1b.ws x.fd1b.m ∧
    le (mul (ofNat x.fd1b.m) (sumQ x.fd1b.ratios))
       (mul x.fd1b.alpha (ofNat (x.fd1b.ratios.length * x.fd1b.ratios.length))) ∧
    le x.fd1b.q0 (add x.fd1b.beta x.fd1b.delta) := by
  unfold verifyFD1 at h
  simp only [Bool.and_eq_true] at h
  have h1 := verifyFD1a_sound x.fd1a h.1
  have h2 := verifyFD1b_sound x.fd1b h.2
  exact ⟨h1.2, h2.1, h2.2.1, h2.2.2⟩

theorem verifyFD2a_sound (x : FD2aCert) (h : verifyFD2a x = true) :
    le (sumQ (x.es.map (fun e => nullCdfFromE e x.t))) (mul (ofNat x.m) x.t) ∧
    le zero (sub (mul (ofNat x.m) x.t) (sumQ (x.es.map (fun e => nullCdfFromE e x.t)))) := by
  unfold verifyFD2a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, allB_iff] at h
  rcases h with ⟨⟨⟨⟨_, ht0⟩, _⟩, _⟩, hbud⟩
  exact ⟨fd2a_compound_e_cdf_sum_le_mt x.es x.m x.t ht0 hbud,
         fd2a_complementary_mass_nonneg x.es x.m x.t ht0 hbud⟩

theorem verifyFD2b_sound (x : FD2bCert) (h : verifyFD2b x = true) :
    lt (mul x.alpha (ofNat (x.j - x.r))) (mul (ofNat x.m) (sub x.pj x.pr)) ∧
    ∃ (hg1 : lt x.gamma one) (hg01 : lt x.gamma0 one),
      lt (peeledBFDR x.alpha x.gamma x.b hg1) (unpeeledBFDR x.alpha x.gamma0 hg01) := by
  unfold verifyFD2b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hrj⟩, _⟩, hα0⟩, _⟩, _⟩, hgg0⟩, hg01⟩, hsl⟩, hpeel⟩
  have hg1 : lt x.gamma one := lt_trans hgg0 hg01
  exact ⟨(fd2b_sl_slope_optimality x.pr x.pj x.alpha x.r x.j x.m hrj).mp hsl,
         ⟨hg1, hg01, fd2b_subset_peeling_tightens x.alpha x.gamma x.gamma0 x.b hα0 hg1 hg01 hpeel⟩⟩

theorem verifyFD2_sound (x : FD2Cert) (h : verifyFD2 x = true) :
    le (sumQ (x.fd2a.es.map (fun e => nullCdfFromE e x.fd2a.t))) (mul (ofNat x.fd2a.m) x.fd2a.t) ∧
    lt (mul x.fd2b.alpha (ofNat (x.fd2b.j - x.fd2b.r)))
       (mul (ofNat x.fd2b.m) (sub x.fd2b.pj x.fd2b.pr)) := by
  unfold verifyFD2 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(verifyFD2a_sound x.fd2a h.1).1, (verifyFD2b_sound x.fd2b h.2).1⟩

theorem verifyFD3a_sound (x : FD3aCert) (h : verifyFD3a x = true) :
    ∃ (hα0 : lt zero x.alpha) (hα1 : lt x.alpha one) (hi : 1 ≤ x.i) (hrm : x.r < x.m),
      lt zero (proc1Thresh x.alpha x.m x.i x.r hα0 hα1 hi hrm) ∧
      lt (proc1Thresh x.alpha x.m x.i x.r hα0 hα1 hi hrm) one := by
  unfold verifyFD3a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ltB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨_, hi⟩, him⟩, hri⟩, hα0⟩, hα1⟩
  have hrm : x.r < x.m := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ x.r) hri) him
  exact ⟨hα0, hα1, hi, hrm,
         fd3a_proc1_strict_pos x.alpha x.m x.i x.r hα0 hα1 hi hrm,
         fd3a_proc1_strict_lt_one x.alpha x.m x.i x.r hα0 hα1 hi hri hrm⟩

theorem verifyFD3b_sound (x : FD3bCert) (h : verifyFD3b x = true) :
    eqv (fallbackSpent x.alpha zero x.ws x.ds) x.alpha ∧
    (∀ L ∈ fallbackLevels x.alpha zero x.ws x.ds, le L x.alpha) ∧
    le one (harmonicFactor x.m x.i) := by
  unfold verifyFD3b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, eqvB_iff, allB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hα, hlen⟩, hws⟩, hsum⟩, hi1⟩, him⟩, _⟩
  exact ⟨fd3b_fallback_mass_conservation x.alpha x.ws x.ds hlen hsum,
         fd3b_fallback_level_le_alpha x.alpha x.ws x.ds hα hlen hws hsum,
         (fd3b_harmonic_factor_ge_one x.m x.i hi1 him).1⟩

theorem verifyFD3_sound (x : FD3Cert) (h : verifyFD3 x = true) :
    eqv (fallbackSpent x.fd3b.alpha zero x.fd3b.ws x.fd3b.ds) x.fd3b.alpha ∧
    le one (harmonicFactor x.fd3b.m x.fd3b.i) := by
  unfold verifyFD3 at h
  simp only [Bool.and_eq_true] at h
  have h2 := verifyFD3b_sound x.fd3b h.2
  exact ⟨h2.1, h2.2.2⟩

theorem verifyFD4a_sound (x : FD4aCert) (h : verifyFD4a x = true) :
    le (sq x.alpha) (carvingThresh x.alpha x.b) ∧
    le (carvingThresh x.alpha x.b) x.alpha ∧
    eqv (add (mul x.eps x.iTot) (mul (sub one x.eps) x.iTot)) x.iTot := by
  unfold verifyFD4a at h
  simp only [Bool.and_eq_true, leB_iff, ltB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hα0, hα1⟩, _⟩, hb1⟩, he0⟩, he1⟩, hi0⟩
  have hc := fd4a_carving_thresh_bounds x.alpha x.b hα0 hα1 hb1
  have hf := fd4a_fisher_info_conservation x.eps x.iTot he0 he1 hi0
  exact ⟨hc.2.1, hc.2.2, hf.2.2⟩

theorem verifyFD4b_sound (x : FD4bCert) (h : verifyFD4b x = true) :
    le (mul (dotQ x.nuPre x.fPre) (sumQ (x.nuPre ++ x.nuSuf)))
       (mul (sumQ x.nuPre) (dotQ (x.nuPre ++ x.nuSuf) (x.fPre ++ x.fSuf))) ∧
    le (dotQ x.nuPre x.fPre) (mul x.alpha (dotQ (x.nuPre ++ x.nuSuf) (x.fPre ++ x.fSuf))) := by
  unfold verifyFD4b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff, allB_iff, isNonDecreasingB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hnuP⟩, hnuS⟩, hf⟩, hnd⟩, hpos⟩, hunc⟩
  exact ⟨fd4b_chebyshev_split x.nuPre x.nuSuf x.fPre x.fSuf h1 h2 hnuP hnuS hnd,
         fd4b_conditional_type1_le_alpha x.nuPre x.nuSuf x.fPre x.fSuf x.alpha h1 h2 hnuP hnuS hf hnd hpos hunc⟩

theorem verifyFD4_sound (x : FD4Cert) (h : verifyFD4 x = true) :
    le (carvingThresh x.fd4a.alpha x.fd4a.b) x.fd4a.alpha ∧
    le (dotQ x.fd4b.nuPre x.fd4b.fPre)
       (mul x.fd4b.alpha (dotQ (x.fd4b.nuPre ++ x.fd4b.nuSuf) (x.fd4b.fPre ++ x.fd4b.fSuf))) := by
  unfold verifyFD4 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(verifyFD4a_sound x.fd4a h.1).2.1, (verifyFD4b_sound x.fd4b h.2).2⟩

theorem verifyFD5a_sound (x : FD5aCert) (h : verifyFD5a x = true) :
    eqv (sumQ x.rU) one ∧
    eqv (tvL1 x.rU x.p) (mul two x.eps0) ∧
    le (dotQ x.r x.es) one := by
  unfold verifyFD5a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff, eqvB_iff,
             allB_iff, listEqvB_iff, upperKKTB_iff, lowerKKTB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha1⟩, h1b⟩, _⟩, _⟩, _⟩, hde⟩,
    h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩,
    hdiffU⟩, hdiffR⟩, hu⟩, hl⟩, hdp_nn⟩, hdm_nn⟩, hgp_nn⟩, hgm_nn⟩,
    hpSum⟩, hdpSum⟩, hdmSum⟩, hgpSum⟩, hgmSum⟩, hrU_one⟩, he_bnds⟩
  have hab : lt x.a x.b := lt_trans ha1 h1b
  have he_lo : ∀ e ∈ x.es, le x.a e := fun e he => (he_bnds e he).1
  have he_hi : ∀ e ∈ x.es, le e x.b := fun e he => (he_bnds e he).2
  exact ⟨fd5a_ripr_normalization x.rU x.p x.dp x.dm x.eps0 h1 h3 hdiffU hpSum hdpSum hdmSum,
         fd5a_ripr_tv_distance_eq_eps0 x.a x.b x.eps0 x.rU x.p x.dp x.dm x.es hab h1 h3 hdiffU hdp_nn hdm_nn hu hl hdpSum hdmSum,
         fd5a_composite_null_e_validity x.a x.b x.eps0 x.delta x.rU x.p x.r x.dp x.dm x.gp x.gm x.es
           hab hde h1 h2 h3 h4 h5 h6 h7 hdiffU hdiffR hu hl hdpSum hdmSum hrU_one hgp_nn hgm_nn hgpSum hgmSum he_lo he_hi⟩

theorem verifyFD5b_sound (x : FD5bCert) (h : verifyFD5b x = true) :
    le (add (mul x.lam x.e1) (mul (sub one x.lam) x.e2)) one ∧
    le zero (martingaleChain x.m0 x.es) ∧
    le (martingaleChain x.m0 x.es) x.m0 := by
  unfold verifyFD5b at h
  simp only [Bool.and_eq_true, leB_iff, allB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hlam0, hlam1⟩, he1⟩, he2⟩, hm0⟩, hes⟩
  have hm := fd5b_supermartingale_chain x.m0 x.es hm0 hes
  exact ⟨fd5b_convex_mixture_closure x.lam x.e1 x.e2 hlam0 hlam1 he1 he2, hm.1, hm.2⟩

theorem verifyFD5_sound (x : FD5Cert) (h : verifyFD5 x = true) :
    eqv (sumQ x.fd5a.rU) one ∧
    eqv (tvL1 x.fd5a.rU x.fd5a.p) (mul two x.fd5a.eps0) ∧
    le (dotQ x.fd5a.r x.fd5a.es) one ∧
    le (martingaleChain x.fd5b.m0 x.fd5b.es) x.fd5b.m0 := by
  unfold verifyFD5 at h
  simp only [Bool.and_eq_true] at h
  have h1 := verifyFD5a_sound x.fd5a h.1
  have h2 := verifyFD5b_sound x.fd5b h.2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2⟩

theorem verifyFD6a_sound (x : FD6aCert) (h : verifyFD6a x = true) :
    ∃ (hk : 0 < x.k),
      le zero (etdAtK x.ps x.k) ∧
      le (etdAtK x.ps x.k) (ofNat x.k) ∧
      le zero (shortlistFDR x.ps x.k hk) ∧
      le (shortlistFDR x.ps x.k hk) one ∧
      eqv (add (shortlistFDR x.ps x.k hk) (divNat (etdAtK x.ps x.k) x.k hk)) one := by
  unfold verifyFD6a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, allB_iff, leB_iff] at h
  rcases h with ⟨hk, hps⟩
  have hp0 : ∀ p ∈ x.ps, le zero p := fun p hp => (hps p hp).1
  have hp1 : ∀ p ∈ x.ps, le p one := fun p hp => (hps p hp).2
  have hetd := fd6a_etd_bounds x.ps x.k hp0 hp1
  have hfdr := fd6a_shortlist_fdr_bounds x.ps x.k hk hp0 hp1
  exact ⟨hk, hetd.1, hetd.2, hfdr.1, hfdr.2, fd6a_etd_fdr_duality x.ps x.k hk⟩

theorem verifyFD6b_sound (x : FD6bCert) (h : verifyFD6b x = true) :
    singletonRescueGate x.ps x.k x.tauEtd x.tauMax = x.expectedRetain ∧
    ((∃ p ∈ x.ps.take x.k, le x.tauMax p) → x.expectedRetain = true) ∧
    ((lt (etdAtK x.ps x.k) x.tauEtd ∧ ∀ p ∈ x.ps.take x.k, lt p x.tauMax) → x.expectedRetain = false) := by
  unfold verifyFD6b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff, allB_iff, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, htauMax⟩, _⟩, _⟩, _⟩, hgate⟩
  refine ⟨hgate, ?_, ?_⟩
  · rintro ⟨p, hmem, hge⟩
    have ht := fd6b_singleton_rescue_sound x.ps x.k x.tauEtd x.tauMax p hmem hge
    exact hgate.symm.trans ht
  · rintro ⟨hetd, hmax⟩
    have hf := fd6b_diffuse_noise_abstain x.ps x.k x.tauEtd x.tauMax htauMax hetd hmax
    exact hgate.symm.trans hf

theorem verifyFD6_sound (x : FD6Cert) (h : verifyFD6 x = true) :
    (∃ (hk : 0 < x.fd6a.k),
      le zero (etdAtK x.fd6a.ps x.fd6a.k) ∧
      le (etdAtK x.fd6a.ps x.fd6a.k) (ofNat x.fd6a.k) ∧
      le zero (shortlistFDR x.fd6a.ps x.fd6a.k hk) ∧
      le (shortlistFDR x.fd6a.ps x.fd6a.k hk) one) ∧
    singletonRescueGate x.fd6b.ps x.fd6b.k x.fd6b.tauEtd x.fd6b.tauMax = x.fd6b.expectedRetain := by
  unfold verifyFD6 at h
  simp only [Bool.and_eq_true] at h
  have ⟨hk, h1, h2, h3, h4, _⟩ := verifyFD6a_sound x.fd6a h.1
  have h6b := verifyFD6b_sound x.fd6b h.2
  exact ⟨⟨hk, h1, h2, h3, h4⟩, h6b.1⟩

theorem verifyFD7a_sound (x : FD7aCert) (h : verifyFD7a x = true) :
    ∃ (hp10 : le zero x.p1) (hp11 : le x.p1 one)
      (hp20 : le zero x.p2) (hp21 : le x.p2 one)
      (hr : lt zero x.r) (hK : 1 < x.kSrc),
      le zero (priorOddsShift x.p1 x.r hp10 hp11 hr) ∧
      le (priorOddsShift x.p2 x.r hp20 hp21 hr) one ∧
      lt (priorOddsShift x.p1 x.r hp10 hp11 hr) (priorOddsShift x.p2 x.r hp20 hp21 hr) ∧
      le one (thinnedRank x.rank x.kSrc x.kTgt hK) ∧
      le (thinnedRank x.rank x.kSrc x.kTgt hK) (ofNat x.rank) := by
  unfold verifyFD7a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp10, hp11⟩, hp20⟩, hp21⟩, h12⟩, hr⟩, hK⟩, hKp1⟩, hKpK⟩, hr1⟩, hrK⟩
  have hb1 := fd7a_prior_odds_bounds x.p1 x.r hp10 hp11 hr
  have hb2 := fd7a_prior_odds_bounds x.p2 x.r hp20 hp21 hr
  have hm := fd7a_prior_odds_strict_mono x.p1 x.p2 x.r hp10 hp11 hp20 hp21 hr h12
  have ht := fd7a_binomial_thinning_shrink x.rank x.kSrc x.kTgt hK hKp1 hKpK hr1 hrK
  exact ⟨hp10, hp11, hp20, hp21, hr, hK, hb1.1, hb2.2, hm, ht.1, ht.2.1⟩

theorem verifyFD7b_sound (x : FD7bCert) (h : verifyFD7b x = true) :
    le (absQ (sub (sub (softRerank x.b1 x.d1) (softRerank x.b2 x.d2)) (sub x.b1 x.b2)))
       (mul two x.bound) := by
  unfold verifyFD7b at h
  simp only [Bool.and_eq_true, leB_iff] at h
  rcases h with ⟨⟨_, hd1⟩, hd2⟩
  exact fd7b_soft_rerank_bounded_margin x.b1 x.b2 x.d1 x.d2 x.bound hd1 hd2

theorem verifyFD7_sound (x : FD7Cert) (h : verifyFD7 x = true) :
    (∃ (hp10 : le zero x.fd7a.p1) (hp11 : le x.fd7a.p1 one)
       (hp20 : le zero x.fd7a.p2) (hp21 : le x.fd7a.p2 one)
       (hr : lt zero x.fd7a.r),
       lt (priorOddsShift x.fd7a.p1 x.fd7a.r hp10 hp11 hr)
          (priorOddsShift x.fd7a.p2 x.fd7a.r hp20 hp21 hr)) ∧
    le (absQ (sub (sub (softRerank x.fd7b.b1 x.fd7b.d1) (softRerank x.fd7b.b2 x.fd7b.d2))
                  (sub x.fd7b.b1 x.fd7b.b2)))
       (mul two x.fd7b.bound) := by
  unfold verifyFD7 at h
  simp only [Bool.and_eq_true] at h
  have ⟨hp10, hp11, hp20, hp21, hr, _, _, _, hmono, _, _⟩ := verifyFD7a_sound x.fd7a h.1
  exact ⟨⟨hp10, hp11, hp20, hp21, hr, hmono⟩, verifyFD7b_sound x.fd7b h.2⟩

theorem verifyFD8a_sound (x : FD8aCert) (h : verifyFD8a x = true) :
    ∃ (hm : 0 < x.mFam),
      lt zero (bbStage2Level x.q x.rSel x.mFam hm) ∧
      le (bbStage2Level x.q x.rSel x.mFam hm) x.q ∧
      lt (bbStage2Level x.q x.rSel x.mFam hm) one := by
  unfold verifyFD8a at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ltB_iff] at h
  rcases h with ⟨⟨⟨hq0, hq1⟩, hr1⟩, hrm⟩
  have hm : 0 < x.mFam := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hr1 hrm)
  exact ⟨hm, fd8a_bb_level_bounds x.q x.rSel x.mFam hq0 hq1 hr1 hrm hm⟩

theorem verifyFD8b_sound (x : FD8bCert) (h : verifyFD8b x = true) :
    ∃ (hr : 0 < x.rSel) (hm : 0 < x.mFam),
      le (divNat (sumQ x.famErrs) x.rSel hr) (divNat (mul (ofNat x.famErrs.length) x.q) x.mFam hm) ∧
      le (divNat (sumQ x.famErrs) x.rSel hr) x.q := by
  unfold verifyFD8b at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, leB_iff, ltB_iff, allB_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hq0, _⟩, hr1⟩, hrm⟩, hlen⟩, hfams⟩
  have hr : 0 < x.rSel := Nat.lt_of_lt_of_le Nat.zero_lt_one hr1
  have hm : 0 < x.mFam := Nat.lt_of_lt_of_le hr hrm
  have heach : ∀ f ∈ x.famErrs, le f (bbStage2Level x.q x.rSel x.mFam hm) := by
    intro f hf
    unfold bbStage2Level
    exact (le_divNat_iff hm).mpr (hfams f hf).2
  exact ⟨hr, hm, fd8b_bb_selective_fdr_bound x.q x.rSel x.mFam x.famErrs (le_of_lt hq0) hr hrm hm hlen heach⟩

theorem verifyFD8_sound (x : FD8Cert) (h : verifyFD8 x = true) :
    (∃ (hm : 0 < x.fd8a.mFam), le (bbStage2Level x.fd8a.q x.fd8a.rSel x.fd8a.mFam hm) x.fd8a.q) ∧
    (∃ (hr : 0 < x.fd8b.rSel), le (divNat (sumQ x.fd8b.famErrs) x.fd8b.rSel hr) x.fd8b.q) := by
  unfold verifyFD8 at h
  simp only [Bool.and_eq_true] at h
  have ⟨hm, _, hle, _⟩ := verifyFD8a_sound x.fd8a h.1
  have ⟨hr, _, _, hq⟩ := verifyFD8b_sound x.fd8b h.2
  exact ⟨⟨hm, hle⟩, ⟨hr, hq⟩⟩

/-- Compositional 8-pillar fail-closed pipeline soundness theorem. -/
theorem verifyFDRCertPipeline_sound (p : FDRCertPipelineCert)
    (h : verifyFDRCertPipeline p = true) :
    le (mixtureRisk p.fd1.fd1a.c p.fd1.fd1a.fw p.fd1.fd1a.f0) p.fd1.fd1a.q ∧
    weightBudgetValid p.fd1.fd1b.ws p.fd1.fd1b.m ∧
    le (sumQ (p.fd2.fd2a.es.map (fun e => nullCdfFromE e p.fd2.fd2a.t)))
       (mul (ofNat p.fd2.fd2a.m) p.fd2.fd2a.t) ∧
    lt (mul p.fd2.fd2b.alpha (ofNat (p.fd2.fd2b.j - p.fd2.fd2b.r)))
       (mul (ofNat p.fd2.fd2b.m) (sub p.fd2.fd2b.pj p.fd2.fd2b.pr)) ∧
    eqv (fallbackSpent p.fd3.fd3b.alpha zero p.fd3.fd3b.ws p.fd3.fd3b.ds) p.fd3.fd3b.alpha ∧
    le one (harmonicFactor p.fd3.fd3b.m p.fd3.fd3b.i) ∧
    le (carvingThresh p.fd4.fd4a.alpha p.fd4.fd4a.b) p.fd4.fd4a.alpha ∧
    le (dotQ p.fd4.fd4b.nuPre p.fd4.fd4b.fPre)
       (mul p.fd4.fd4b.alpha (dotQ (p.fd4.fd4b.nuPre ++ p.fd4.fd4b.nuSuf) (p.fd4.fd4b.fPre ++ p.fd4.fd4b.fSuf))) ∧
    eqv (sumQ p.fd5.fd5a.rU) one ∧
    le (dotQ p.fd5.fd5a.r p.fd5.fd5a.es) one ∧
    le (martingaleChain p.fd5.fd5b.m0 p.fd5.fd5b.es) p.fd5.fd5b.m0 ∧
    singletonRescueGate p.fd6.fd6b.ps p.fd6.fd6b.k p.fd6.fd6b.tauEtd p.fd6.fd6b.tauMax =
      p.fd6.fd6b.expectedRetain ∧
    le (absQ (sub (sub (softRerank p.fd7.fd7b.b1 p.fd7.fd7b.d1) (softRerank p.fd7.fd7b.b2 p.fd7.fd7b.d2))
                  (sub p.fd7.fd7b.b1 p.fd7.fd7b.b2)))
       (mul two p.fd7.fd7b.bound) ∧
    (∃ (hr : 0 < p.fd8.fd8b.rSel), le (divNat (sumQ p.fd8.fd8b.famErrs) p.fd8.fd8b.rSel hr) p.fd8.fd8b.q) := by
  unfold verifyFDRCertPipeline at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  have s1 := verifyFD1_sound p.fd1 h1
  have s2 := verifyFD2_sound p.fd2 h2
  have s3 := verifyFD3_sound p.fd3 h3
  have s4 := verifyFD4_sound p.fd4 h4
  have s5 := verifyFD5_sound p.fd5 h5
  have s6 := verifyFD6_sound p.fd6 h6
  have s7 := verifyFD7_sound p.fd7 h7
  have s8 := verifyFD8_sound p.fd8 h8
  exact ⟨s1.1, s1.2.1, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2.2.1, s5.2.2.2, s6.2, s7.2, s8.2⟩

/-! ### 80 Kernel-Checked Golden Vectors (Positive, Boundary, Bug Witnesses) -/

inductive GoldenPayload where
  | fd1a (c : FD1aCert)
  | fd1b (c : FD1bCert)
  | fd2a (c : FD2aCert)
  | fd2b (c : FD2bCert)
  | fd3a (c : FD3aCert)
  | fd3b (c : FD3bCert)
  | fd4a (c : FD4aCert)
  | fd4b (c : FD4bCert)
  | fd5a (c : FD5aCert)
  | fd5b (c : FD5bCert)
  | fd6a (c : FD6aCert)
  | fd6b (c : FD6bCert)
  | fd7a (c : FD7aCert)
  | fd7b (c : FD7bCert)
  | fd8a (c : FD8aCert)
  | fd8b (c : FD8bCert)
  deriving Repr

def GoldenPayload.verify : GoldenPayload → Bool
  | .fd1a c => verifyFD1a c
  | .fd1b c => verifyFD1b c
  | .fd2a c => verifyFD2a c
  | .fd2b c => verifyFD2b c
  | .fd3a c => verifyFD3a c
  | .fd3b c => verifyFD3b c
  | .fd4a c => verifyFD4a c
  | .fd4b c => verifyFD4b c
  | .fd5a c => verifyFD5a c
  | .fd5b c => verifyFD5b c
  | .fd6a c => verifyFD6a c
  | .fd6b c => verifyFD6b c
  | .fd7a c => verifyFD7a c
  | .fd7b c => verifyFD7b c
  | .fd8a c => verifyFD8a c
  | .fd8b c => verifyFD8b c

/-- Exact canonical rational residual for 4-way cross-language parity. -/
def GoldenPayload.residual : GoldenPayload → RatQ
  | .fd1a c => sub c.q (mixtureRisk c.c c.fw c.f0)
  | .fd1b c => sub (mul c.alpha (ofNat (c.ratios.length * c.ratios.length))) (mul (ofNat c.m) (sumQ c.ratios))
  | .fd2a c => sub (mul (ofNat c.m) c.t) (sumQ (c.es.map (fun e => nullCdfFromE e c.t)))
  | .fd2b c => sub (mul (ofNat c.m) (sub c.pj c.pr)) (mul c.alpha (ofNat (c.j - c.r)))
  | .fd3a c => sub (proc1Denom c.alpha c.m c.i c.r) (proc1Numer c.alpha c.r)
  | .fd3b c => sub c.alpha (fallbackSpent c.alpha zero c.ws c.ds)
  | .fd4a c => sub c.alpha (carvingThresh c.alpha c.b)
  | .fd4b c =>
      sub (mul (sumQ c.nuPre) (dotQ (c.nuPre ++ c.nuSuf) (c.fPre ++ c.fSuf)))
          (mul (dotQ c.nuPre c.fPre) (sumQ (c.nuPre ++ c.nuSuf)))
  | .fd5a c => sub one (dotQ c.r c.es)
  | .fd5b c => sub c.m0 (martingaleChain c.m0 c.es)
  | .fd6a c => sub (ofNat c.k) (etdAtK c.ps c.k)
  | .fd6b c => maxQ (sub (etdAtK c.ps c.k) c.tauEtd) (sub (maxListQ (c.ps.take c.k)) c.tauMax)
  | .fd7a c =>
      sub (mul (mul c.p2 c.r) (priorOddsDenom c.p1 c.r))
          (mul (mul c.p1 c.r) (priorOddsDenom c.p2 c.r))
  | .fd7b c =>
      sub (mul two c.bound)
          (absQ (sub (sub (softRerank c.b1 c.d1) (softRerank c.b2 c.d2)) (sub c.b1 c.b2)))
  | .fd8a c => sub (mul c.q (ofNat c.mFam)) (mul c.q (ofNat c.rSel))
  | .fd8b c => sub (mul c.q (ofNat c.rSel)) (sumQ c.famErrs)

structure GoldenVector where
  id : String
  pillar : String
  kind : String
  payload : GoldenPayload
  expectedVerdict : Bool
  deriving Repr

private def mkQ (n : Int) (d : Int) (hd : 0 < d) : RatQ := mkPos n d hd

def goldenVectors : List GoldenVector := [
  -- FD1a (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD1a-01", pillar := "FD1a", kind := "positive", expectedVerdict := true,
    payload := .fd1a { c := mkQ 1 40 (by decide), fw := mkQ 1 20 (by decide), f0 := mkQ 1 20 (by decide),
                       q0 := mkQ 1 19 (by decide), beta := mkQ 1 20 (by decide), q := mkQ 1 10 (by decide) } },
  { id := "GV-FD1a-02", pillar := "FD1a", kind := "positive", expectedVerdict := true,
    payload := .fd1a { c := mkQ 1 20 (by decide), fw := one, f0 := mkQ 1 19 (by decide),
                       q0 := mkQ 1 19 (by decide), beta := mkQ 1 20 (by decide), q := mkQ 1 10 (by decide) } },
  { id := "GV-FD1a-03", pillar := "FD1a", kind := "boundary", expectedVerdict := true,
    payload := .fd1a { c := mkQ 1 5 (by decide), fw := mkQ 1 5 (by decide), f0 := mkQ 1 9 (by decide),
                       q0 := mkQ 1 9 (by decide), beta := mkQ 1 10 (by decide), q := mkQ 1 5 (by decide) } },
  { id := "GV-FD1a-04", pillar := "FD1a", kind := "bug", expectedVerdict := false,
    payload := .fd1a { c := mkQ 1 20 (by decide), fw := one, f0 := mkQ 1 10 (by decide),
                       q0 := mkQ 1 19 (by decide), beta := mkQ 1 20 (by decide), q := mkQ 1 10 (by decide) } },
  { id := "GV-FD1a-05", pillar := "FD1a", kind := "bug", expectedVerdict := false,
    payload := .fd1a { c := mkQ 1 5 (by decide), fw := mkQ 1 2 (by decide), f0 := mkQ 1 19 (by decide),
                       q0 := mkQ 1 19 (by decide), beta := mkQ 1 20 (by decide), q := mkQ 1 10 (by decide) } },

  -- FD1b (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD1b-01", pillar := "FD1b", kind := "positive", expectedVerdict := true,
    payload := .fd1b { m := 4, alpha := mkQ 1 10 (by decide),
                       ws := [one, one, one, one],
                       ratios := [mkQ 1 40 (by decide), mkQ 1 25 (by decide)],
                       q0 := mkQ 7 100 (by decide), qr := mkQ 1 20 (by decide),
                       beta := mkQ 1 20 (by decide), delta := mkQ 3 100 (by decide) } },
  { id := "GV-FD1b-02", pillar := "FD1b", kind := "positive", expectedVerdict := true,
    payload := .fd1b { m := 2, alpha := mkQ 1 5 (by decide),
                       ws := [mkQ 3 2 (by decide), mkQ 1 2 (by decide)],
                       ratios := [mkQ 1 10 (by decide)],
                       q0 := mkQ 3 50 (by decide), qr := mkQ 1 25 (by decide),
                       beta := mkQ 1 20 (by decide), delta := mkQ 1 50 (by decide) } },
  { id := "GV-FD1b-03", pillar := "FD1b", kind := "boundary", expectedVerdict := true,
    payload := .fd1b { m := 2, alpha := mkQ 1 10 (by decide),
                       ws := [one, one],
                       ratios := [mkQ 1 20 (by decide)],
                       q0 := mkQ 7 100 (by decide), qr := mkQ 1 20 (by decide),
                       beta := mkQ 1 20 (by decide), delta := mkQ 1 50 (by decide) } },
  { id := "GV-FD1b-04", pillar := "FD1b", kind := "bug", expectedVerdict := false,
    payload := .fd1b { m := 2, alpha := mkQ 1 10 (by decide),
                       ws := [mkQ 3 2 (by decide), mkQ 3 2 (by decide)],
                       ratios := [mkQ 1 20 (by decide)],
                       q0 := mkQ 1 20 (by decide), qr := mkQ 1 20 (by decide),
                       beta := mkQ 1 20 (by decide), delta := mkQ 1 50 (by decide) } },
  { id := "GV-FD1b-05", pillar := "FD1b", kind := "bug", expectedVerdict := false,
    payload := .fd1b { m := 2, alpha := mkQ 1 10 (by decide),
                       ws := [one, one],
                       ratios := [mkQ 1 20 (by decide)],
                       q0 := mkQ 1 10 (by decide), qr := mkQ 1 20 (by decide),
                       beta := mkQ 1 20 (by decide), delta := mkQ 1 50 (by decide) } },

  -- FD2a (5 vectors)
  { id := "GV-FD2a-01", pillar := "FD2a", kind := "positive", expectedVerdict := true,
    payload := .fd2a { m := 4, t := mkQ 1 10 (by decide),
                       es := [mkQ 1 2 (by decide), one, mkQ 3 2 (by decide), one] } },
  { id := "GV-FD2a-02", pillar := "FD2a", kind := "positive", expectedVerdict := true,
    payload := .fd2a { m := 3, t := mkQ 1 4 (by decide),
                       es := [mkQ 1 2 (by decide), one, mkQ 1 2 (by decide)] } },
  { id := "GV-FD2a-03", pillar := "FD2a", kind := "boundary", expectedVerdict := true,
    payload := .fd2a { m := 2, t := mkQ 1 2 (by decide),
                       es := [one, one] } },
  { id := "GV-FD2a-04", pillar := "FD2a", kind := "bug", expectedVerdict := false,
    payload := .fd2a { m := 2, t := mkQ 1 2 (by decide),
                       es := [mkQ 3 2 (by decide), mkQ 3 2 (by decide)] } },
  { id := "GV-FD2a-05", pillar := "FD2a", kind := "bug", expectedVerdict := false,
    payload := .fd2a { m := 2, t := mkQ 1 10 (by decide),
                       es := [mkQ (-1) 2 (by decide), mkQ 3 2 (by decide)] } },

  -- FD2b (5 vectors)
  { id := "GV-FD2b-01", pillar := "FD2b", kind := "positive", expectedVerdict := true,
    payload := .fd2b { m := 10, r := 2, j := 4, b := 1, alpha := mkQ 1 10 (by decide),
                       pr := mkQ 1 100 (by decide), pj := mkQ 1 20 (by decide),
                       gamma := mkQ 1 10 (by decide), gamma0 := mkQ 9 10 (by decide) } },
  { id := "GV-FD2b-02", pillar := "FD2b", kind := "positive", expectedVerdict := true,
    payload := .fd2b { m := 8, r := 1, j := 3, b := 2, alpha := mkQ 1 20 (by decide),
                       pr := mkQ 1 200 (by decide), pj := mkQ 1 25 (by decide),
                       gamma := mkQ 1 20 (by decide), gamma0 := mkQ 19 20 (by decide) } },
  { id := "GV-FD2b-03", pillar := "FD2b", kind := "boundary", expectedVerdict := true,
    payload := .fd2b { m := 4, r := 1, j := 2, b := 1, alpha := mkQ 1 10 (by decide),
                       pr := mkQ 1 100 (by decide), pj := mkQ 1 25 (by decide),
                       gamma := mkQ 1 5 (by decide), gamma0 := mkQ 4 5 (by decide) } },
  { id := "GV-FD2b-04", pillar := "FD2b", kind := "bug", expectedVerdict := false,
    payload := .fd2b { m := 10, r := 2, j := 4, b := 1, alpha := mkQ 1 10 (by decide),
                       pr := mkQ 1 100 (by decide), pj := mkQ 1 50 (by decide),
                       gamma := mkQ 1 10 (by decide), gamma0 := mkQ 9 10 (by decide) } },
  { id := "GV-FD2b-05", pillar := "FD2b", kind := "bug", expectedVerdict := false,
    payload := .fd2b { m := 10, r := 2, j := 4, b := 1, alpha := mkQ 1 10 (by decide),
                       pr := mkQ 1 100 (by decide), pj := mkQ 1 20 (by decide),
                       gamma := mkQ 1 10 (by decide), gamma0 := one } },

  -- FD3a (5 vectors)
  { id := "GV-FD3a-01", pillar := "FD3a", kind := "positive", expectedVerdict := true,
    payload := .fd3a { m := 10, i := 3, r := 1, alpha := mkQ 1 10 (by decide) } },
  { id := "GV-FD3a-02", pillar := "FD3a", kind := "positive", expectedVerdict := true,
    payload := .fd3a { m := 5, i := 4, r := 2, alpha := mkQ 1 20 (by decide) } },
  { id := "GV-FD3a-03", pillar := "FD3a", kind := "boundary", expectedVerdict := true,
    payload := .fd3a { m := 2, i := 1, r := 0, alpha := mkQ 1 10 (by decide) } },
  { id := "GV-FD3a-04", pillar := "FD3a", kind := "bug", expectedVerdict := false,
    payload := .fd3a { m := 4, i := 2, r := 2, alpha := mkQ 1 10 (by decide) } },
  { id := "GV-FD3a-05", pillar := "FD3a", kind := "bug", expectedVerdict := false,
    payload := .fd3a { m := 4, i := 4, r := 1, alpha := mkQ 1 10 (by decide) } },

  -- FD3b (5 vectors)
  { id := "GV-FD3b-01", pillar := "FD3b", kind := "positive", expectedVerdict := true,
    payload := .fd3b { alpha := mkQ 1 10 (by decide),
                       ws := [mkQ 1 2 (by decide), mkQ 1 4 (by decide), mkQ 1 4 (by decide)],
                       ds := [true, false, true], m := 3, i := 2, level := mkQ 3 40 (by decide) } },
  { id := "GV-FD3b-02", pillar := "FD3b", kind := "positive", expectedVerdict := true,
    payload := .fd3b { alpha := mkQ 1 20 (by decide),
                       ws := [mkQ 1 4 (by decide), mkQ 1 4 (by decide), mkQ 1 4 (by decide), mkQ 1 4 (by decide)],
                       ds := [false, true, true, false], m := 4, i := 4, level := mkQ 1 40 (by decide) } },
  { id := "GV-FD3b-03", pillar := "FD3b", kind := "boundary", expectedVerdict := true,
    payload := .fd3b { alpha := mkQ 1 10 (by decide),
                       ws := [one], ds := [false], m := 1, i := 1, level := mkQ 1 10 (by decide) } },
  { id := "GV-FD3b-04", pillar := "FD3b", kind := "bug", expectedVerdict := false,
    payload := .fd3b { alpha := mkQ 1 10 (by decide),
                       ws := [mkQ 3 4 (by decide), mkQ 1 2 (by decide)],
                       ds := [true, false], m := 2, i := 1, level := mkQ 1 20 (by decide) } },
  { id := "GV-FD3b-05", pillar := "FD3b", kind := "bug", expectedVerdict := false,
    payload := .fd3b { alpha := mkQ 1 10 (by decide),
                       ws := [mkQ 1 2 (by decide), mkQ 1 2 (by decide)],
                       ds := [true, false], m := 2, i := 3, level := mkQ 1 20 (by decide) } },

  -- FD4a (5 vectors)
  { id := "GV-FD4a-01", pillar := "FD4a", kind := "positive", expectedVerdict := true,
    payload := .fd4a { alpha := mkQ 1 10 (by decide), b := mkQ 1 2 (by decide),
                       eps := half, iTot := ofNat 10 } },
  { id := "GV-FD4a-02", pillar := "FD4a", kind := "positive", expectedVerdict := true,
    payload := .fd4a { alpha := mkQ 1 10 (by decide), b := mkQ 1 20 (by decide),
                       eps := half, iTot := ofNat 8 } },
  { id := "GV-FD4a-03", pillar := "FD4a", kind := "boundary", expectedVerdict := true,
    payload := .fd4a { alpha := mkQ 1 10 (by decide), b := mkQ 1 10 (by decide),
                       eps := half, iTot := one } },
  { id := "GV-FD4a-04", pillar := "FD4a", kind := "bug", expectedVerdict := false,
    payload := .fd4a { alpha := mkQ 1 10 (by decide), b := mkQ 3 2 (by decide),
                       eps := half, iTot := ofNat 4 } },
  { id := "GV-FD4a-05", pillar := "FD4a", kind := "bug", expectedVerdict := false,
    payload := .fd4a { alpha := one, b := half, eps := half, iTot := ofNat 4 } },

  -- FD4b (5 vectors)
  { id := "GV-FD4b-01", pillar := "FD4b", kind := "positive", expectedVerdict := true,
    payload := .fd4b { nuPre := [mkQ 1 10 (by decide)],
                       nuSuf := [mkQ 9 10 (by decide)],
                       fPre := [one], fSuf := [ofNat 2], alpha := mkQ 1 10 (by decide) } },
  { id := "GV-FD4b-02", pillar := "FD4b", kind := "positive", expectedVerdict := true,
    payload := .fd4b { nuPre := [mkQ 1 20 (by decide), mkQ 1 20 (by decide)],
                       nuSuf := [mkQ 2 5 (by decide), mkQ 1 2 (by decide)],
                       fPre := [mkQ 1 2 (by decide), one],
                       fSuf := [mkQ 3 2 (by decide), ofNat 3], alpha := mkQ 1 10 (by decide) } },
  { id := "GV-FD4b-03", pillar := "FD4b", kind := "boundary", expectedVerdict := true,
    payload := .fd4b { nuPre := [mkQ 1 5 (by decide)], nuSuf := [mkQ 4 5 (by decide)],
                       fPre := [one], fSuf := [one], alpha := mkQ 1 5 (by decide) } },
  { id := "GV-FD4b-04", pillar := "FD4b", kind := "bug", expectedVerdict := false,
    payload := .fd4b { nuPre := [one], nuSuf := [one],
                       fPre := [ofNat 3], fSuf := [one], alpha := half } },
  { id := "GV-FD4b-05", pillar := "FD4b", kind := "bug", expectedVerdict := false,
    payload := .fd4b { nuPre := [half], nuSuf := [half],
                       fPre := [one], fSuf := [ofNat 2], alpha := mkQ 1 10 (by decide) } },

  -- FD5a (5 vectors)
  { id := "GV-FD5a-01", pillar := "FD5a", kind := "positive", expectedVerdict := true,
    payload := .fd5a { a := half, b := mkQ 4 3 (by decide),
                       eps0 := mkQ 1 10 (by decide), delta := mkQ 1 20 (by decide),
                       rU := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       p := [half, half],
                       r := [mkQ 11 20 (by decide), mkQ 9 20 (by decide)],
                       dp := [mkQ 1 10 (by decide), zero],
                       dm := [zero, mkQ 1 10 (by decide)],
                       gp := [mkQ 1 20 (by decide), zero],
                       gm := [zero, mkQ 1 20 (by decide)],
                       es := [mkQ 4 3 (by decide), half] } },
  { id := "GV-FD5a-02", pillar := "FD5a", kind := "positive", expectedVerdict := true,
    payload := .fd5a { a := half, b := mkQ 5 3 (by decide),
                       eps0 := mkQ 1 20 (by decide), delta := mkQ 1 40 (by decide),
                       rU := [mkQ 3 10 (by decide), half, mkQ 1 5 (by decide)],
                       p := [quarter, half, quarter],
                       r := [mkQ 11 40 (by decide), half, mkQ 9 40 (by decide)],
                       dp := [mkQ 1 20 (by decide), zero, zero],
                       dm := [zero, zero, mkQ 1 20 (by decide)],
                       gp := [mkQ 1 40 (by decide), zero, zero],
                       gm := [zero, zero, mkQ 1 40 (by decide)],
                       es := [mkQ 5 3 (by decide), mkQ 4 5 (by decide), half] } },
  { id := "GV-FD5a-03", pillar := "FD5a", kind := "boundary", expectedVerdict := true,
    payload := .fd5a { a := half, b := mkQ 4 3 (by decide),
                       eps0 := mkQ 1 10 (by decide), delta := mkQ 1 10 (by decide),
                       rU := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       p := [half, half],
                       r := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       dp := [mkQ 1 10 (by decide), zero],
                       dm := [zero, mkQ 1 10 (by decide)],
                       gp := [mkQ 1 10 (by decide), zero],
                       gm := [zero, mkQ 1 10 (by decide)],
                       es := [mkQ 4 3 (by decide), half] } },
  { id := "GV-FD5a-04", pillar := "FD5a", kind := "bug", expectedVerdict := false,
    payload := .fd5a { a := half, b := mkQ 4 3 (by decide),
                       eps0 := mkQ 1 10 (by decide), delta := mkQ 1 10 (by decide),
                       rU := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       p := [half, half],
                       r := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       dp := [mkQ 1 10 (by decide), zero],
                       dm := [zero, mkQ 1 10 (by decide)],
                       gp := [mkQ 1 10 (by decide), zero],
                       gm := [zero, mkQ 1 10 (by decide)],
                       es := [mkQ 8 5 (by decide), mkQ 2 5 (by decide)] } },
  { id := "GV-FD5a-05", pillar := "FD5a", kind := "bug", expectedVerdict := false,
    payload := .fd5a { a := half, b := mkQ 4 3 (by decide),
                       eps0 := mkQ 1 10 (by decide), delta := mkQ 1 10 (by decide),
                       rU := [mkQ 7 10 (by decide), mkQ 2 5 (by decide)],
                       p := [half, half],
                       r := [mkQ 3 5 (by decide), mkQ 2 5 (by decide)],
                       dp := [mkQ 1 5 (by decide), zero],
                       dm := [zero, mkQ 1 10 (by decide)],
                       gp := [mkQ 1 10 (by decide), zero],
                       gm := [zero, mkQ 1 10 (by decide)],
                       es := [mkQ 4 3 (by decide), half] } },

  -- FD5b (5 vectors)
  { id := "GV-FD5b-01", pillar := "FD5b", kind := "positive", expectedVerdict := true,
    payload := .fd5b { lam := half, e1 := mkQ 4 5 (by decide), e2 := mkQ 9 10 (by decide),
                       m0 := one, es := [mkQ 9 10 (by decide), mkQ 4 5 (by decide), one] } },
  { id := "GV-FD5b-02", pillar := "FD5b", kind := "positive", expectedVerdict := true,
    payload := .fd5b { lam := quarter, e1 := mkQ 1 2 (by decide), e2 := one,
                       m0 := ofNat 5, es := [mkQ 3 4 (by decide), mkQ 4 5 (by decide)] } },
  { id := "GV-FD5b-03", pillar := "FD5b", kind := "boundary", expectedVerdict := true,
    payload := .fd5b { lam := one, e1 := one, e2 := one,
                       m0 := one, es := [one, one] } },
  { id := "GV-FD5b-04", pillar := "FD5b", kind := "bug", expectedVerdict := false,
    payload := .fd5b { lam := half, e1 := mkQ 6 5 (by decide), e2 := one,
                       m0 := one, es := [mkQ 9 10 (by decide)] } },
  { id := "GV-FD5b-05", pillar := "FD5b", kind := "bug", expectedVerdict := false,
    payload := .fd5b { lam := half, e1 := one, e2 := one,
                       m0 := one, es := [mkQ 9 10 (by decide), mkQ 11 10 (by decide)] } },

  -- FD6a (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD6a-01", pillar := "FD6a", kind := "positive", expectedVerdict := true,
    payload := .fd6a { ps := [mkQ 4 5 (by decide), mkQ 3 5 (by decide),
                              mkQ 2 5 (by decide), mkQ 1 5 (by decide)], k := 4 } },
  { id := "GV-FD6a-02", pillar := "FD6a", kind := "positive", expectedVerdict := true,
    payload := .fd6a { ps := pink1Shortlist, k := 10 } },
  { id := "GV-FD6a-03", pillar := "FD6a", kind := "boundary", expectedVerdict := true,
    payload := .fd6a { ps := [one, one, one], k := 3 } },
  { id := "GV-FD6a-04", pillar := "FD6a", kind := "bug", expectedVerdict := false,
    payload := .fd6a { ps := [mkQ 3 2 (by decide), mkQ 6 5 (by decide)], k := 2 } },
  { id := "GV-FD6a-05", pillar := "FD6a", kind := "bug", expectedVerdict := false,
    payload := .fd6a { ps := [half, quarter], k := 0 } },

  -- FD6b (5 vectors: 2 positive [singleton rescue + diffuse abstain], 1 boundary, 2 bug)
  { id := "GV-FD6b-01", pillar := "FD6b", kind := "positive", expectedVerdict := true,
    payload := .fd6b { ps := pink1Shortlist, k := 10,
                       tauEtd := mkQ 5 4 (by decide), tauMax := quarter,
                       expectedRetain := true } },
  { id := "GV-FD6b-02", pillar := "FD6b", kind := "positive", expectedVerdict := true,
    payload := .fd6b { ps := [mkQ 2 25 (by decide), mkQ 7 100 (by decide),
                              mkQ 3 50 (by decide), mkQ 1 20 (by decide), mkQ 1 20 (by decide)],
                       k := 5, tauEtd := mkQ 5 4 (by decide), tauMax := quarter,
                       expectedRetain := false } },
  { id := "GV-FD6b-03", pillar := "FD6b", kind := "boundary", expectedVerdict := true,
    payload := .fd6b { ps := [quarter, quarter, quarter, quarter, quarter],
                       k := 5, tauEtd := mkQ 5 4 (by decide), tauMax := quarter,
                       expectedRetain := true } },
  { id := "GV-FD6b-04", pillar := "FD6b", kind := "bug", expectedVerdict := false,
    payload := .fd6b { ps := pink1Shortlist, k := 10,
                       tauEtd := mkQ 5 4 (by decide), tauMax := quarter,
                       expectedRetain := false } },
  { id := "GV-FD6b-05", pillar := "FD6b", kind := "bug", expectedVerdict := false,
    payload := .fd6b { ps := [half, half], k := 2,
                       tauEtd := quarter, tauMax := half,
                       expectedRetain := true } },

  -- FD7a (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD7a-01", pillar := "FD7a", kind := "positive", expectedVerdict := true,
    payload := .fd7a { p1 := quarter, p2 := mkQ 3 5 (by decide), r := ofNat 3,
                       rank := 10, kSrc := 100, kTgt := 25 } },
  { id := "GV-FD7a-02", pillar := "FD7a", kind := "positive", expectedVerdict := true,
    payload := .fd7a { p1 := tenth, p2 := half, r := quarter,
                       rank := 5, kSrc := 372, kTgt := 38 } },
  { id := "GV-FD7a-03", pillar := "FD7a", kind := "boundary", expectedVerdict := true,
    payload := .fd7a { p1 := zero, p2 := one, r := one,
                       rank := 1, kSrc := 2, kTgt := 2 } },
  { id := "GV-FD7a-04", pillar := "FD7a", kind := "bug", expectedVerdict := false,
    payload := .fd7a { p1 := half, p2 := mkQ 6 5 (by decide), r := two,
                       rank := 3, kSrc := 10, kTgt := 5 } },
  { id := "GV-FD7a-05", pillar := "FD7a", kind := "bug", expectedVerdict := false,
    payload := .fd7a { p1 := quarter, p2 := mkQ 3 4 (by decide), r := zero,
                       rank := 3, kSrc := 10, kTgt := 5 } },

  -- FD7b (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD7b-01", pillar := "FD7b", kind := "positive", expectedVerdict := true,
    payload := .fd7b { b1 := mkQ 3 2 (by decide), b2 := half,
                       d1 := quarter, d2 := mkQ (-1) 4 (by decide), bound := half } },
  { id := "GV-FD7b-02", pillar := "FD7b", kind := "positive", expectedVerdict := true,
    payload := .fd7b { b1 := mkQ 4 5 (by decide), b2 := fifth,
                       d1 := mkQ (-1) 4 (by decide), d2 := mkQ 1 8 (by decide), bound := quarter } },
  { id := "GV-FD7b-03", pillar := "FD7b", kind := "boundary", expectedVerdict := true,
    payload := .fd7b { b1 := two, b2 := one, d1 := zero, d2 := zero, bound := zero } },
  { id := "GV-FD7b-04", pillar := "FD7b", kind := "bug", expectedVerdict := false,
    payload := .fd7b { b1 := mkQ 4 5 (by decide), b2 := half,
                       d1 := mkQ (-4) 5 (by decide), d2 := zero, bound := quarter } },
  { id := "GV-FD7b-05", pillar := "FD7b", kind := "bug", expectedVerdict := false,
    payload := .fd7b { b1 := one, b2 := half, d1 := zero, d2 := zero, bound := mkQ (-1) 4 (by decide) } },

  -- FD8a (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD8a-01", pillar := "FD8a", kind := "positive", expectedVerdict := true,
    payload := .fd8a { q := twentieth, rSel := 2, mFam := 10 } },
  { id := "GV-FD8a-02", pillar := "FD8a", kind := "positive", expectedVerdict := true,
    payload := .fd8a { q := tenth, rSel := 5, mFam := 25 } },
  { id := "GV-FD8a-03", pillar := "FD8a", kind := "boundary", expectedVerdict := true,
    payload := .fd8a { q := twentieth, rSel := 8, mFam := 8 } },
  { id := "GV-FD8a-04", pillar := "FD8a", kind := "bug", expectedVerdict := false,
    payload := .fd8a { q := twentieth, rSel := 12, mFam := 10 } },
  { id := "GV-FD8a-05", pillar := "FD8a", kind := "bug", expectedVerdict := false,
    payload := .fd8a { q := twentieth, rSel := 0, mFam := 10 } },

  -- FD8b (5 vectors: 2 positive, 1 boundary, 2 bug)
  { id := "GV-FD8b-01", pillar := "FD8b", kind := "positive", expectedVerdict := true,
    payload := .fd8b { q := twentieth, rSel := 2, mFam := 10,
                       famErrs := [mkQ 1 100 (by decide), mkQ 1 200 (by decide)] } },
  { id := "GV-FD8b-02", pillar := "FD8b", kind := "positive", expectedVerdict := true,
    payload := .fd8b { q := tenth, rSel := 3, mFam := 6,
                       famErrs := [twentieth, mkQ 1 25 (by decide), mkQ 1 50 (by decide)] } },
  { id := "GV-FD8b-03", pillar := "FD8b", kind := "boundary", expectedVerdict := true,
    payload := .fd8b { q := tenth, rSel := 2, mFam := 2,
                       famErrs := [tenth, tenth] } },
  { id := "GV-FD8b-04", pillar := "FD8b", kind := "bug", expectedVerdict := false,
    payload := .fd8b { q := twentieth, rSel := 2, mFam := 10,
                       famErrs := [twentieth, twentieth] } },
  { id := "GV-FD8b-05", pillar := "FD8b", kind := "bug", expectedVerdict := false,
    payload := .fd8b { q := twentieth, rSel := 2, mFam := 10,
                       famErrs := [mkQ 1 100 (by decide), mkQ 1 100 (by decide), mkQ 1 100 (by decide)] } }
]

theorem goldenVectors_count : goldenVectors.length = 80 := rfl

theorem goldenVectors_all_match :
    goldenVectors.all (fun v => v.payload.verify == v.expectedVerdict) = true := by
  decide

end Checkers
end FDRCert
