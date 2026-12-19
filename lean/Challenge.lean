import FDRCert

/-!
# Challenge — Palomar Day-0 Verification Target for FDRCert v1.0.0

Single-import verification challenge pinning definitional unfoldings (`rfl`),
31 curated headline soundness theorems across all 5 pillars (`FD1`–`FD5`),
compositional pipeline soundness (`verifyFDRCertPipeline_sound`), all 10
`BUG1a`–`BUG5b` constructive refutations, and strict Pure-`Init` axiom hygiene
(`⊆ {propext, Quot.sound}` — zero `Classical.choice`, zero `sorryAx`,
zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

open FDRCert
open FDRCert.RatQ
open FDRCert.FD1
open FDRCert.FD2
open FDRCert.FD3
open FDRCert.FD4
open FDRCert.FD5
open FDRCert.Checkers

/-! ### Definitional Unfoldings (`rfl`) -/

example (c fw f0 : RatQ) :
    mixtureRisk c fw f0 = add (mul c fw) (mul (sub one c) f0) := rfl

example (e t : RatQ) :
    nullCdfFromE e t = minQ one (mul e t) := rfl

example (p alpha : RatQ) (k m : Nat) :
    slObjective p alpha k m = sub (mul (ofNat m) p) (mul alpha (ofNat k)) := rfl

example (alpha : RatQ) (m i r : Nat) :
    proc1Denom alpha m i r = add (mul (ofNat i) alpha) (mul (ofNat (m - r)) (sub one alpha)) := rfl

example (alpha b : RatQ) :
    carvingThresh alpha b = maxQ (mul b alpha) (sq alpha) := rfl

example (m i : Nat) :
    harmonicFactor m i = add one (sub (harmonicQ m) (harmonicQ (m - i + 1))) := rfl

example (p : FDRCertPipelineCert) :
    verifyFDRCertPipeline p =
      (verifyFD1 p.fd1 && verifyFD2 p.fd2 && verifyFD3 p.fd3 &&
       verifyFD4 p.fd4 && verifyFD5 p.fd5) := rfl

/-! ### Pillar 1 (`FD1a` + `FD1b`): Certified Two-Branch Weighted Benjamini–Hochberg -/

example (q beta q0 : RatQ) (hcal : eqv (mul q0 (sub one beta)) (sub q beta)) :
    eqv (add q0 (mul (sub one q0) beta)) q :=
  fd1a_calibration_identity q beta q0 hcal

example (q beta q0 : RatQ)
    (hb0 : lt zero beta) (hbq : lt beta q) (hq1 : lt q one)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta)) :
    lt zero q0 ∧ lt q0 q ∧ lt q0 one :=
  fd1a_calibrated_fallback_bounds q beta q0 hb0 hbq hq1 hcal

example (c fw f0 q0 beta q : RatQ)
    (hc0 : le zero c) (hc1 : le c one)
    (hfw1 : le fw one) (hf0 : le f0 q0)
    (hb0 : lt zero beta) (hbq : lt beta q) (hq1 : lt q one)
    (hcal : eqv (mul q0 (sub one beta)) (sub q beta))
    (hbranch : le fw q ∨ le c beta) :
    le (mixtureRisk c fw f0) q :=
  fd1a_certified_two_branch_fdr c fw f0 q0 beta q hc0 hc1 hfw1 hf0 hb0 hbq hq1 hcal hbranch

example (m : Nat) (alpha : RatQ) (ratios : List RatQ)
    (heach : ∀ r ∈ ratios, le (mul (ofNat m) r) (mul alpha (ofNat ratios.length))) :
    le (mul (ofNat m) (sumQ ratios)) (mul alpha (ofNat (ratios.length * ratios.length))) :=
  fd1b_self_consistent_weighted_sum m alpha ratios heach

example (q0 qr beta delta : RatQ)
    (htv : le (absQ (sub q0 qr)) delta) (hqr : le qr beta) :
    le q0 (add beta delta) :=
  fd1b_tv_boundary_margin q0 qr beta delta htv hqr

example (x : FD1Cert) (h : verifyFD1 x = true) :
    le (mixtureRisk x.fd1a.c x.fd1a.fw x.fd1a.f0) x.fd1a.q ∧
    weightBudgetValid x.fd1b.ws x.fd1b.m ∧
    le (mul (ofNat x.fd1b.m) (sumQ x.fd1b.ratios))
       (mul x.fd1b.alpha (ofNat (x.fd1b.ratios.length * x.fd1b.ratios.length))) ∧
    le x.fd1b.q0 (add x.fd1b.beta x.fd1b.delta) :=
  verifyFD1_sound x h

/-! ### Pillar 2 (`FD2a` + `FD2b`): Compound-p Support-Line Local FDR & Subset Peeling -/

example (es : List RatQ) (m : Nat) (t : RatQ)
    (ht0 : le zero t) (hbudget : le (sumQ es) (ofNat m)) :
    le (sumQ (es.map (fun e => nullCdfFromE e t))) (mul (ofNat m) t) :=
  fd2a_compound_e_cdf_sum_le_mt es m t ht0 hbudget

example (es : List RatQ) (m : Nat) (t : RatQ)
    (ht0 : le zero t) (hbudget : le (sumQ es) (ofNat m)) :
    le zero (sub (mul (ofNat m) t) (sumQ (es.map (fun e => nullCdfFromE e t)))) :=
  fd2a_complementary_mass_nonneg es m t ht0 hbudget

example (pr pj alpha : RatQ) (r j m : Nat) (hrj : r < j) :
    lt (slObjective pr alpha r m) (slObjective pj alpha j m) ↔
    lt (mul alpha (ofNat (j - r))) (mul (ofNat m) (sub pj pr)) :=
  fd2b_sl_slope_optimality pr pj alpha r j m hrj

example (alpha gamma gamma0 : RatQ) (b : Nat)
    (hα0 : lt zero alpha) (hg1 : lt gamma one) (hg01 : lt gamma0 one)
    (hpeel : lt (mul (ofNat b) (mul (sub one gamma) (sub one gamma0))) (sub gamma0 gamma)) :
    lt (peeledBFDR alpha gamma b hg1) (unpeeledBFDR alpha gamma0 hg01) :=
  fd2b_subset_peeling_tightens alpha gamma gamma0 b hα0 hg1 hg01 hpeel

example (alpha : RatQ) (k : Nat) (hα0 : lt zero alpha) (hα1 : lt alpha one) (hk : 2 ≤ k) :
    lt alpha (prop33Inflation alpha k) :=
  fd2b_prop33_finite_sample_inflation alpha k hα0 hα1 hk

example (x : FD2Cert) (h : verifyFD2 x = true) :
    le (sumQ (x.fd2a.es.map (fun e => nullCdfFromE e x.fd2a.t))) (mul (ofNat x.fd2a.m) x.fd2a.t) ∧
    lt (mul x.fd2b.alpha (ofNat (x.fd2b.j - x.fd2b.r)))
       (mul (ofNat x.fd2b.m) (sub x.fd2b.pj x.fd2b.pr)) :=
  verifyFD2_sound x h

/-! ### Pillar 3 (`FD3a` + `FD3b`): Ordered Sequential Rejection-Count & Fallback Procedures -/

example (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hri : r + 1 ≤ i) (hrm : r < m) :
    lt (proc1Thresh alpha m i r hα0 hα1 hi hrm) one :=
  fd3a_proc1_strict_lt_one alpha m i r hα0 hα1 hi hri hrm

example (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hrm : r < m) :
    lt (proc1Thresh alpha m (i + 1) r hα0 hα1 (Nat.le_trans hi (Nat.le_succ i)) hrm)
       (proc1Thresh alpha m i r hα0 hα1 hi hrm) :=
  fd3a_proc1_decreases_in_pos alpha m i r hα0 hα1 hi hrm

example (alpha : RatQ) (m i r : Nat)
    (hα0 : lt zero alpha) (hα1 : lt alpha one) (hi : 1 ≤ i) (hr1m : r + 1 < m) :
    lt (proc1Thresh alpha m i r hα0 hα1 hi (Nat.lt_trans (Nat.lt_succ_self r) hr1m))
       (proc1Thresh alpha m i (r + 1) hα0 hα1 hi hr1m) :=
  fd3a_proc1_increases_in_rej alpha m i r hα0 hα1 hi hr1m

example (alpha : RatQ) (ws : List RatQ) (ds : List Bool)
    (hlen : ws.length = ds.length) (hwsum : eqv (sumQ ws) one) :
    eqv (fallbackSpent alpha zero ws ds) alpha :=
  fd3b_fallback_mass_conservation alpha ws ds hlen hwsum

example (L : RatQ) (m i : Nat) (hL : le zero L) (hi1 : 1 ≤ i) (him : i ≤ m) :
    le (divPos L (harmonicFactor m i) (fd3b_harmonic_factor_ge_one m i hi1 him).2) L :=
  fd3b_harmonic_shrinkage L m i hL hi1 him

example (x : FD3Cert) (h : verifyFD3 x = true) :
    eqv (fallbackSpent x.fd3b.alpha zero x.fd3b.ws x.fd3b.ds) x.fd3b.alpha ∧
    le one (harmonicFactor x.fd3b.m x.fd3b.i) :=
  verifyFD3_sound x h

/-! ### Pillar 4 (`FD4a` + `FD4b`): Post-Selection p-Carving & Monotone-Density Chebyshev -/

example (alpha b : RatQ) (hα0 : lt zero alpha) (hα1 : lt alpha one) (hb1 : le b one) :
    lt zero (carvingThresh alpha b) ∧
    le (sq alpha) (carvingThresh alpha b) ∧
    le (carvingThresh alpha b) alpha :=
  fd4a_carving_thresh_bounds alpha b hα0 hα1 hb1

example (alpha b : RatQ) (hα0 : lt zero alpha) (hα1 : lt alpha one) (hb1 : lt b one) :
    lt (carvingThresh alpha b) alpha :=
  fd4a_carving_strict_lt_alpha alpha b hα0 hα1 hb1

example (eps iTot : RatQ) (heps0 : le zero eps) (heps1 : le eps one) (hi0 : le zero iTot) :
    le zero (mul eps iTot) ∧
    le zero (mul (sub one eps) iTot) ∧
    eqv (add (mul eps iTot) (mul (sub one eps) iTot)) iTot :=
  fd4a_fisher_info_conservation eps iTot heps0 heps1 hi0

example (nuPre nuSuf fPre fSuf : List RatQ)
    (hlenPre : nuPre.length = fPre.length) (hlenSuf : nuSuf.length = fSuf.length)
    (hnuPre : ∀ w ∈ nuPre, le zero w) (hnuSuf : ∀ w ∈ nuSuf, le zero w)
    (hnd : isNonDecreasing (fPre ++ fSuf)) :
    le (mul (dotQ nuPre fPre) (sumQ (nuPre ++ nuSuf)))
       (mul (sumQ nuPre) (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) :=
  fd4b_chebyshev_split nuPre nuSuf fPre fSuf hlenPre hlenSuf hnuPre hnuSuf hnd

example (nuPre nuSuf fPre fSuf : List RatQ) (alpha : RatQ)
    (hlenPre : nuPre.length = fPre.length) (hlenSuf : nuSuf.length = fSuf.length)
    (hnuPre : ∀ w ∈ nuPre, le zero w) (hnuSuf : ∀ w ∈ nuSuf, le zero w)
    (hfAll : ∀ x ∈ fPre ++ fSuf, le zero x)
    (hnd : isNonDecreasing (fPre ++ fSuf))
    (hsumPos : lt zero (sumQ (nuPre ++ nuSuf)))
    (huncond : le (sumQ nuPre) (mul alpha (sumQ (nuPre ++ nuSuf)))) :
    le (dotQ nuPre fPre) (mul alpha (dotQ (nuPre ++ nuSuf) (fPre ++ fSuf))) :=
  fd4b_conditional_type1_le_alpha nuPre nuSuf fPre fSuf alpha hlenPre hlenSuf hnuPre hnuSuf hfAll hnd hsumPos huncond

example (x : FD4Cert) (h : verifyFD4 x = true) :
    le (carvingThresh x.fd4a.alpha x.fd4a.b) x.fd4a.alpha ∧
    le (dotQ x.fd4b.nuPre x.fd4b.fPre)
       (mul x.fd4b.alpha (dotQ (x.fd4b.nuPre ++ x.fd4b.nuSuf) (x.fd4b.fPre ++ x.fd4b.fSuf))) :=
  verifyFD4_sound x h

/-! ### Pillar 5 (`FD5a` + `FD5b`): TV-Ball Composite-Null RIPr & Supermartingale Closure -/

example (rU p dp dm : List RatQ) (eps0 : RatQ)
    (hlenRP : rU.length = p.length) (hlenD : dp.length = dm.length)
    (hdiff : listEqv (zipSub rU p) (zipSub dp dm))
    (hpSum : eqv (sumQ p) one) (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0) :
    eqv (sumQ rU) one :=
  fd5a_ripr_normalization rU p dp dm eps0 hlenRP hlenD hdiff hpSum hdpSum hdmSum

example (a b eps0 : RatQ) (rU p dp dm es : List RatQ)
    (hab : lt a b) (h1 : rU.length = p.length) (h2 : dp.length = dm.length)
    (hdiff : listEqv (zipSub rU p) (zipSub dp dm))
    (hdp_nn : ∀ x ∈ dp, le zero x) (hdm_nn : ∀ y ∈ dm, le zero y)
    (hu : upperKKT b dp es) (hl : lowerKKT a dm es)
    (hdpSum : eqv (sumQ dp) eps0) (hdmSum : eqv (sumQ dm) eps0) :
    eqv (tvL1 rU p) (mul two eps0) :=
  fd5a_ripr_tv_distance_eq_eps0 a b eps0 rU p dp dm es hab h1 h2 hdiff hdp_nn hdm_nn hu hl hdpSum hdmSum

example (a b eps0 delta : RatQ) (rU p r dp dm gp gm es : List RatQ)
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
    le (dotQ r es) one :=
  fd5a_composite_null_e_validity a b eps0 delta rU p r dp dm gp gm es
    hab hde h1 h2 h3 h4 h5 h6 h7 hdiffU hdiffR hu hl hdpSum hdmSum hrU_one
    hgp_nn hgm_nn hgpSum hgmSum he_lo he_hi

example (ws es : List RatQ) (hlen : ws.length = es.length) (hw : ∀ w ∈ ws, le zero w)
    (hwsum : eqv (sumQ ws) one) (he : ∀ e ∈ es, le e one) :
    le (dotQ ws es) one :=
  fd5b_convex_list_closure ws es hlen hw hwsum he

example (m0 : RatQ) (es : List RatQ) (hm0 : le zero m0) (hes : ∀ e ∈ es, le zero e ∧ le e one) :
    le zero (martingaleChain m0 es) ∧ le (martingaleChain m0 es) m0 :=
  fd5b_supermartingale_chain m0 es hm0 hes

example (x : FD5Cert) (h : verifyFD5 x = true) :
    eqv (sumQ x.fd5a.rU) one ∧
    eqv (tvL1 x.fd5a.rU x.fd5a.p) (mul two x.fd5a.eps0) ∧
    le (dotQ x.fd5a.r x.fd5a.es) one ∧
    le (martingaleChain x.fd5b.m0 x.fd5b.es) x.fd5b.m0 :=
  verifyFD5_sound x h

/-! ### Compositional Pipeline & All 10 Refuted Failure Modes (`BUG1a`–`BUG5b`) -/

example (p : FDRCertPipelineCert) (h : verifyFDRCertPipeline p = true) :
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
    le (martingaleChain p.fd5.fd5b.m0 p.fd5.fd5b.es) p.fd5.fd5b.m0 :=
  verifyFDRCertPipeline_sound p h

example : goldenVectors.length = 50 := goldenVectors_count
example : goldenVectors.all (fun v => v.payload.verify == v.expectedVerdict) = true :=
  goldenVectors_all_match

example := bug1a_uncalibrated_fallback_breach
example := bug1b_inflated_weight_budget_witness
example := bug2a_overbudget_compound_e_witness
example := bug2b_prop33_inflation_witness
example := bug3a_dropped_denom_ge_one
example := bug3b_nonreset_fallback_leaks_alpha
example := bug4a_naive_unadjusted_alpha_breach
example := bug4b_decreasing_density_reverses_chebyshev
example := bug5a_unclipped_lr_breaches_tv_ball
example := bug5b_mismatched_ab_breaks_normalization

/-! ### Axiom Audit of All 31 Curated Headline Theorems (`⊆ {propext, Quot.sound}`) -/

/-- info: 'FDRCert.FD1.fd1a_calibration_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_calibration_identity

/-- info: 'FDRCert.FD1.fd1a_calibrated_fallback_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_calibrated_fallback_bounds

/-- info: 'FDRCert.FD1.fd1a_certified_two_branch_fdr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_certified_two_branch_fdr

/-- info: 'FDRCert.FD1.fd1b_self_consistent_weighted_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1b_self_consistent_weighted_sum

/-- info: 'FDRCert.FD1.fd1b_tv_boundary_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1b_tv_boundary_margin

/-- info: 'FDRCert.Checkers.verifyFD1_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD1_sound

/-- info: 'FDRCert.FD2.fd2a_compound_e_cdf_sum_le_mt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2a_compound_e_cdf_sum_le_mt

/-- info: 'FDRCert.FD2.fd2a_complementary_mass_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2a_complementary_mass_nonneg

/-- info: 'FDRCert.FD2.fd2b_sl_slope_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2b_sl_slope_optimality

/-- info: 'FDRCert.FD2.fd2b_subset_peeling_tightens' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2b_subset_peeling_tightens

/-- info: 'FDRCert.FD2.fd2b_prop33_finite_sample_inflation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2b_prop33_finite_sample_inflation

/-- info: 'FDRCert.Checkers.verifyFD2_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD2_sound

/-- info: 'FDRCert.FD3.fd3a_proc1_strict_lt_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_strict_lt_one

/-- info: 'FDRCert.FD3.fd3a_proc1_decreases_in_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_decreases_in_pos

/-- info: 'FDRCert.FD3.fd3a_proc1_increases_in_rej' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_increases_in_rej

/-- info: 'FDRCert.FD3.fd3b_fallback_mass_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_fallback_mass_conservation

/-- info: 'FDRCert.FD3.fd3b_harmonic_shrinkage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_harmonic_shrinkage

/-- info: 'FDRCert.Checkers.verifyFD3_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD3_sound

/-- info: 'FDRCert.FD4.fd4a_carving_thresh_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_thresh_bounds

/-- info: 'FDRCert.FD4.fd4a_carving_strict_lt_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_strict_lt_alpha

/-- info: 'FDRCert.FD4.fd4a_fisher_info_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_fisher_info_conservation

/-- info: 'FDRCert.FD4.fd4b_chebyshev_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4b_chebyshev_split

/-- info: 'FDRCert.FD4.fd4b_conditional_type1_le_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4b_conditional_type1_le_alpha

/-- info: 'FDRCert.Checkers.verifyFD4_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD4_sound

/-- info: 'FDRCert.FD5.fd5a_ripr_normalization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_ripr_normalization

/-- info: 'FDRCert.FD5.fd5a_ripr_tv_distance_eq_eps0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_ripr_tv_distance_eq_eps0

/-- info: 'FDRCert.FD5.fd5a_composite_null_e_validity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_composite_null_e_validity

/-- info: 'FDRCert.FD5.fd5b_convex_list_closure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_convex_list_closure

/-- info: 'FDRCert.FD5.fd5b_supermartingale_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_supermartingale_chain

/-- info: 'FDRCert.Checkers.verifyFD5_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD5_sound

/-- info: 'FDRCert.Checkers.verifyFDRCertPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFDRCertPipeline_sound
