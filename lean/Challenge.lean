import FDRCert

/-!
# Challenge — Palomar Day-0 Verification Target for FDRCert v1.1.0

Single-import verification challenge pinning definitional unfoldings (`rfl`),
49 curated headline soundness theorems across all 8 pillars (`FD1`–`FD8`),
compositional pipeline soundness (`verifyFDRCertPipeline_sound`), all 16
`BUG1a`–`BUG8b` constructive refutations, and strict Pure-`Init` axiom hygiene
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
open FDRCert.FD6
open FDRCert.FD7
open FDRCert.FD8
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

example (ps : List RatQ) (k : Nat) :
    etdAtK ps k = sumQ (ps.take k) := rfl

example (ps : List RatQ) (k : Nat) (hk : 0 < k) :
    shortlistFDR ps k hk = sub one (divNat (etdAtK ps k) k hk) := rfl

example (base delta : RatQ) :
    softRerank base delta = add base delta := rfl

example (q : RatQ) (rSel mFam : Nat) (hm : 0 < mFam) :
    bbStage2Level q rSel mFam hm = divNat (mul q (ofNat rSel)) mFam hm := rfl

example (p : FDRCertPipelineCert) :
    verifyFDRCertPipeline p =
      (verifyFD1 p.fd1 && verifyFD2 p.fd2 && verifyFD3 p.fd3 && verifyFD4 p.fd4 &&
       verifyFD5 p.fd5 && verifyFD6 p.fd6 && verifyFD7 p.fd7 && verifyFD8 p.fd8) := rfl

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

/-! ### Pillar 6 (`FD6a` + `FD6b`): Shortlist Trust (`ETD@K`) & Singleton-Rescue 2D Pareto Gate -/

example (ps : List RatQ) (k : Nat) (hp0 : ∀ p ∈ ps, le zero p) (hp1 : ∀ p ∈ ps, le p one) :
    le zero (etdAtK ps k) ∧ le (etdAtK ps k) (ofNat k) :=
  fd6a_etd_bounds ps k hp0 hp1

example (ps : List RatQ) (k : Nat) (hk : 0 < k)
    (hp0 : ∀ p ∈ ps, le zero p) (hp1 : ∀ p ∈ ps, le p one) :
    le zero (shortlistFDR ps k hk) ∧ le (shortlistFDR ps k hk) one :=
  fd6a_shortlist_fdr_bounds ps k hk hp0 hp1

example (ps1 ps2 : List RatQ) (k : Nat) (hk : 0 < k) (hlt : lt (etdAtK ps1 k) (etdAtK ps2 k)) :
    lt (shortlistFDR ps2 k hk) (shortlistFDR ps1 k hk) :=
  fd6a_etd_mono_fdr_anti ps1 ps2 k hk hlt

example (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ)
    (p : RatQ) (hmem : p ∈ ps.take k) (hge : le tauMax p) :
    singletonRescueGate ps k tauEtd tauMax = true :=
  fd6b_singleton_rescue_sound ps k tauEtd tauMax p hmem hge

example (ps : List RatQ) (k : Nat) (tauEtd tauMax : RatQ)
    (htauMax : lt zero tauMax)
    (hetd : lt (etdAtK ps k) tauEtd)
    (hmax : ∀ p ∈ ps.take k, lt p tauMax) :
    singletonRescueGate ps k tauEtd tauMax = false :=
  fd6b_diffuse_noise_abstain ps k tauEtd tauMax htauMax hetd hmax

example (x : FD6Cert) (h : verifyFD6 x = true) :
    (∃ (hk : 0 < x.fd6a.k),
      le zero (etdAtK x.fd6a.ps x.fd6a.k) ∧
      le (etdAtK x.fd6a.ps x.fd6a.k) (ofNat x.fd6a.k) ∧
      le zero (shortlistFDR x.fd6a.ps x.fd6a.k hk) ∧
      le (shortlistFDR x.fd6a.ps x.fd6a.k hk) one) ∧
    singletonRescueGate x.fd6b.ps x.fd6b.k x.fd6b.tauEtd x.fd6b.tauMax = x.fd6b.expectedRetain :=
  verifyFD6_sound x h

/-! ### Pillar 7 (`FD7a` + `FD7b`): Bayes Prior-Odds Transport, Binomial Thinning & Soft Reranking -/

example (p r : RatQ) (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) :
    le zero (priorOddsShift p r hp0 hp1 hr) ∧ le (priorOddsShift p r hp0 hp1 hr) one :=
  fd7a_prior_odds_bounds p r hp0 hp1 hr

example (p1 p2 r : RatQ)
    (hp10 : le zero p1) (hp11 : le p1 one)
    (hp20 : le zero p2) (hp21 : le p2 one)
    (hr : lt zero r) (h12 : lt p1 p2) :
    lt (priorOddsShift p1 r hp10 hp11 hr) (priorOddsShift p2 r hp20 hp21 hr) :=
  fd7a_prior_odds_strict_mono p1 p2 r hp10 hp11 hp20 hp21 hr h12

example (p r : RatQ) (hp0 : le zero p) (hp1 : le p one) (hr : lt zero r) (hr1 : eqv r one) :
    eqv (priorOddsShift p r hp0 hp1 hr) p :=
  fd7a_prior_odds_identity p r hp0 hp1 hr hr1

example (r K Kp : Nat) (hK : 1 < K) (hKp1 : 1 ≤ Kp) (hKpK : Kp ≤ K) (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    le one (thinnedRank r K Kp hK) ∧
    le (thinnedRank r K Kp hK) (ofNat r) ∧
    le (thinnedRank r K Kp hK) (ofNat Kp) :=
  fd7a_binomial_thinning_shrink r K Kp hK hKp1 hKpK hr1 hrK

example (b1 b2 d1 d2 bound : RatQ) (hd1 : le (absQ d1) bound) (hd2 : le (absQ d2) bound) :
    le (absQ (sub (sub (softRerank b1 d1) (softRerank b2 d2)) (sub b1 b2))) (mul two bound) :=
  fd7b_soft_rerank_bounded_margin b1 b2 d1 d2 bound hd1 hd2

example (x : FD7Cert) (h : verifyFD7 x = true) :
    (∃ (hp10 : le zero x.fd7a.p1) (hp11 : le x.fd7a.p1 one)
       (hp20 : le zero x.fd7a.p2) (hp21 : le x.fd7a.p2 one)
       (hr : lt zero x.fd7a.r),
       lt (priorOddsShift x.fd7a.p1 x.fd7a.r hp10 hp11 hr)
          (priorOddsShift x.fd7a.p2 x.fd7a.r hp20 hp21 hr)) ∧
    le (absQ (sub (sub (softRerank x.fd7b.b1 x.fd7b.d1) (softRerank x.fd7b.b2 x.fd7b.d2))
                  (sub x.fd7b.b1 x.fd7b.b2)))
       (mul two x.fd7b.bound) :=
  verifyFD7_sound x h

/-! ### Pillar 8 (`FD8a` + `FD8b`): 2-Stage Benjamini–Bogomolov Hierarchical Selective FDR -/

example (q : RatQ) (rSel mFam : Nat)
    (hq0 : lt zero q) (hq1 : lt q one)
    (hr1 : 1 ≤ rSel) (hrm : rSel ≤ mFam) (hm : 0 < mFam) :
    lt zero (bbStage2Level q rSel mFam hm) ∧
    le (bbStage2Level q rSel mFam hm) q ∧
    lt (bbStage2Level q rSel mFam hm) one :=
  fd8a_bb_level_bounds q rSel mFam hq0 hq1 hr1 hrm hm

example (q : RatQ) (rSel mFam : Nat) (hq0 : lt zero q) (hrm : rSel < mFam) (hm : 0 < mFam) :
    lt (bbStage2Level q rSel mFam hm) q :=
  fd8a_bb_strict_shrinkage q rSel mFam hq0 hrm hm

example (q : RatQ) (mFam : Nat) (hm : 0 < mFam) :
    eqv (bbStage2Level q mFam mFam hm) q :=
  fd8a_bb_bh_reduction q mFam hm

example (q : RatQ) (rSel mFam : Nat) (famErrs : List RatQ)
    (hq0 : le zero q) (hr : 0 < rSel) (hrm : rSel ≤ mFam) (hm : 0 < mFam)
    (hlen : famErrs.length ≤ rSel)
    (heach : ∀ f ∈ famErrs, le f (bbStage2Level q rSel mFam hm)) :
    le (divNat (sumQ famErrs) rSel hr) (divNat (mul (ofNat famErrs.length) q) mFam hm) ∧
    le (divNat (sumQ famErrs) rSel hr) q :=
  fd8b_bb_selective_fdr_bound q rSel mFam famErrs hq0 hr hrm hm hlen heach

example (q : RatQ) (rSel1 rSel2 mFam k1 k2 mG : Nat)
    (hq0 : lt zero q) (hm : 0 < mFam) (hmg : 0 < mG)
    (hr : rSel1 ≤ rSel2) (hk : k1 < k2) (hr1pos : 0 < rSel1) :
    lt (bbStepupThresh q rSel1 mFam k1 mG hm hmg) (bbStepupThresh q rSel1 mFam k2 mG hm hmg) ∧
    le (bbStepupThresh q rSel1 mFam k1 mG hm hmg) (bbStepupThresh q rSel2 mFam k1 mG hm hmg) :=
  fd8b_bb_stepup_threshold_mono q rSel1 rSel2 mFam k1 k2 mG hq0 hm hmg hr hk hr1pos

example (x : FD8Cert) (h : verifyFD8 x = true) :
    (∃ (hm : 0 < x.fd8a.mFam), le (bbStage2Level x.fd8a.q x.fd8a.rSel x.fd8a.mFam hm) x.fd8a.q) ∧
    (∃ (hr : 0 < x.fd8b.rSel), le (divNat (sumQ x.fd8b.famErrs) x.fd8b.rSel hr) x.fd8b.q) :=
  verifyFD8_sound x h

/-! ### Compositional 8-Pillar Pipeline & All 16 Refuted Failure Modes (`BUG1a`–`BUG8b`) -/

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
    le (martingaleChain p.fd5.fd5b.m0 p.fd5.fd5b.es) p.fd5.fd5b.m0 ∧
    singletonRescueGate p.fd6.fd6b.ps p.fd6.fd6b.k p.fd6.fd6b.tauEtd p.fd6.fd6b.tauMax =
      p.fd6.fd6b.expectedRetain ∧
    le (absQ (sub (sub (softRerank p.fd7.fd7b.b1 p.fd7.fd7b.d1) (softRerank p.fd7.fd7b.b2 p.fd7.fd7b.d2))
                  (sub p.fd7.fd7b.b1 p.fd7.fd7b.b2)))
       (mul two p.fd7.fd7b.bound) ∧
    (∃ (hr : 0 < p.fd8.fd8b.rSel), le (divNat (sumQ p.fd8.fd8b.famErrs) p.fd8.fd8b.rSel hr) p.fd8.fd8b.q) :=
  verifyFDRCertPipeline_sound p h

example : goldenVectors.length = 80 := goldenVectors_count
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
example := bug6a_uncalibrated_etd_exceeds_k
example := bug6b_pure_etd_drops_singleton
example := bug7a_naive_prob_scale_overflow
example := bug7b_unbounded_hard_filter_drops_cognate
example := bug8a_unadjusted_stage2_inflates_fdr
example := bug8b_overselect_family_breach

/-! ### Axiom Audit of All 49 Curated Headline Theorems (`⊆ {propext, Quot.sound}`) -/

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

/-- info: 'FDRCert.FD6.fd6a_etd_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_etd_bounds

/-- info: 'FDRCert.FD6.fd6a_shortlist_fdr_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_shortlist_fdr_bounds

/-- info: 'FDRCert.FD6.fd6a_etd_mono_fdr_anti' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_etd_mono_fdr_anti

/-- info: 'FDRCert.FD6.fd6b_singleton_rescue_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6b_singleton_rescue_sound

/-- info: 'FDRCert.FD6.fd6b_diffuse_noise_abstain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6b_diffuse_noise_abstain

/-- info: 'FDRCert.Checkers.verifyFD6_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD6_sound

/-- info: 'FDRCert.FD7.fd7a_prior_odds_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7a_prior_odds_bounds

/-- info: 'FDRCert.FD7.fd7a_prior_odds_strict_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7a_prior_odds_strict_mono

/-- info: 'FDRCert.FD7.fd7a_prior_odds_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7a_prior_odds_identity

/-- info: 'FDRCert.FD7.fd7a_binomial_thinning_shrink' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7a_binomial_thinning_shrink

/-- info: 'FDRCert.FD7.fd7b_soft_rerank_bounded_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7b_soft_rerank_bounded_margin

/-- info: 'FDRCert.Checkers.verifyFD7_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD7_sound

/-- info: 'FDRCert.FD8.fd8a_bb_level_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.fd8a_bb_level_bounds

/-- info: 'FDRCert.FD8.fd8a_bb_strict_shrinkage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.fd8a_bb_strict_shrinkage

/-- info: 'FDRCert.FD8.fd8a_bb_bh_reduction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.fd8a_bb_bh_reduction

/-- info: 'FDRCert.FD8.fd8b_bb_selective_fdr_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.fd8b_bb_selective_fdr_bound

/-- info: 'FDRCert.FD8.fd8b_bb_stepup_threshold_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.fd8b_bb_stepup_threshold_mono

/-- info: 'FDRCert.Checkers.verifyFD8_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD8_sound

/-- info: 'FDRCert.Checkers.verifyFDRCertPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFDRCertPipeline_sound
