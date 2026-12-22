import FDRCert

/-!
# VerifyAxioms — Constructive Axiom Audit for FDRCert v1.1.0

Every theorem in the 8-pillar certified multiple-testing, compound-`p` Support-Line local FDR,
ordered sequential fallback, post-selection `p`-carving, TV-ball composite-null `RIPr`,
shortlist `ETD@K`/Singleton-Rescue Pareto gate, Bayes prior-odds/soft reranking, and 2-stage
Benjamini–Bogomolov hierarchical FDR proof tower depends strictly on `⊆ {propext, Quot.sound}`
(`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`,
`0` `Lean.trustCompiler`, `0` `bv_decide`, `0` `grind`).
-/

-- RatQ Core (5)
/-- info: 'FDRCert.RatQ.add_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.RatQ.add_le_add

/-- info: 'FDRCert.RatQ.divPos_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.RatQ.divPos_le_iff

/-- info: 'FDRCert.RatQ.harmonicQ_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.RatQ.harmonicQ_mono

/-- info: 'FDRCert.RatQ.dotQ_ge_mul_sumQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.RatQ.dotQ_ge_mul_sumQ

/-- info: 'FDRCert.RatQ.dotQ_le_mul_sumQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.RatQ.dotQ_le_mul_sumQ

-- Pillar FD1: Certified Weighted Benjamini–Hochberg (8)
/-- info: 'FDRCert.FD1.fd1a_calibration_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_calibration_identity

/-- info: 'FDRCert.FD1.fd1a_calibrated_fallback_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_calibrated_fallback_bounds

/-- info: 'FDRCert.FD1.fd1a_certified_two_branch_fdr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1a_certified_two_branch_fdr

/-- info: 'FDRCert.FD1.fd1b_self_consistent_single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1b_self_consistent_single

/-- info: 'FDRCert.FD1.fd1b_self_consistent_weighted_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1b_self_consistent_weighted_sum

/-- info: 'FDRCert.FD1.fd1b_tv_boundary_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.fd1b_tv_boundary_margin

/-- info: 'FDRCert.FD1.bug1a_uncalibrated_fallback_breach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.bug1a_uncalibrated_fallback_breach

/-- info: 'FDRCert.FD1.bug1b_inflated_weight_budget_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD1.bug1b_inflated_weight_budget_witness

-- Pillar FD2: Compound-p Support-Line Local FDR & Subset Peeling (8)
/-- info: 'FDRCert.FD2.fd2a_null_cdf_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.fd2a_null_cdf_bounds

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

/-- info: 'FDRCert.FD2.bug2a_overbudget_compound_e_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.bug2a_overbudget_compound_e_witness

/-- info: 'FDRCert.FD2.bug2b_prop33_inflation_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD2.bug2b_prop33_inflation_witness

-- Pillar FD3: Ordered Sequential Rejection-Count & Fallback Procedures (12)
/-- info: 'FDRCert.FD3.fd3a_proc1_denom_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_denom_pos

/-- info: 'FDRCert.FD3.fd3a_proc1_strict_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_strict_pos

/-- info: 'FDRCert.FD3.fd3a_proc1_strict_lt_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_strict_lt_one

/-- info: 'FDRCert.FD3.fd3a_proc1_decreases_in_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_decreases_in_pos

/-- info: 'FDRCert.FD3.fd3a_proc1_increases_in_rej' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3a_proc1_increases_in_rej

/-- info: 'FDRCert.FD3.fd3b_fallback_spent_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_fallback_spent_invariant

/-- info: 'FDRCert.FD3.fd3b_fallback_mass_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_fallback_mass_conservation

/-- info: 'FDRCert.FD3.fd3b_fallback_level_le_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_fallback_level_le_alpha

/-- info: 'FDRCert.FD3.fd3b_harmonic_factor_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_harmonic_factor_ge_one

/-- info: 'FDRCert.FD3.fd3b_harmonic_shrinkage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.fd3b_harmonic_shrinkage

/-- info: 'FDRCert.FD3.bug3a_dropped_denom_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.bug3a_dropped_denom_ge_one

/-- info: 'FDRCert.FD3.bug3b_nonreset_fallback_leaks_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD3.bug3b_nonreset_fallback_leaks_alpha

-- Pillar FD4: Post-Selection p-Carving & Monotone-Density Chebyshev (10)
/-- info: 'FDRCert.FD4.fd4a_carving_thresh_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_thresh_bounds

/-- info: 'FDRCert.FD4.fd4a_carving_switch_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_switch_ge

/-- info: 'FDRCert.FD4.fd4a_carving_switch_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_switch_le

/-- info: 'FDRCert.FD4.fd4a_carving_strict_lt_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_carving_strict_lt_alpha

/-- info: 'FDRCert.FD4.fd4a_fisher_info_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4a_fisher_info_conservation

/-- info: 'FDRCert.FD4.fd4b_chebyshev_cross' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4b_chebyshev_cross

/-- info: 'FDRCert.FD4.fd4b_chebyshev_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4b_chebyshev_split

/-- info: 'FDRCert.FD4.fd4b_conditional_type1_le_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.fd4b_conditional_type1_le_alpha

/-- info: 'FDRCert.FD4.bug4a_naive_unadjusted_alpha_breach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.bug4a_naive_unadjusted_alpha_breach

/-- info: 'FDRCert.FD4.bug4b_decreasing_density_reverses_chebyshev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD4.bug4b_decreasing_density_reverses_chebyshev

-- Pillar FD5: TV-Ball Composite-Null RIPr & Supermartingale Closure (10)
/-- info: 'FDRCert.FD5.fd5a_ripr_normalization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_ripr_normalization

/-- info: 'FDRCert.FD5.fd5a_ripr_tv_distance_eq_eps0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_ripr_tv_distance_eq_eps0

/-- info: 'FDRCert.FD5.fd5a_ripr_center_expectation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_ripr_center_expectation

/-- info: 'FDRCert.FD5.fd5a_composite_null_e_validity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5a_composite_null_e_validity

/-- info: 'FDRCert.FD5.fd5b_convex_mixture_closure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_convex_mixture_closure

/-- info: 'FDRCert.FD5.fd5b_convex_list_closure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_convex_list_closure

/-- info: 'FDRCert.FD5.fd5b_supermartingale_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_supermartingale_step

/-- info: 'FDRCert.FD5.fd5b_supermartingale_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.fd5b_supermartingale_chain

/-- info: 'FDRCert.FD5.bug5a_unclipped_lr_breaches_tv_ball' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.bug5a_unclipped_lr_breaches_tv_ball

/-- info: 'FDRCert.FD5.bug5b_mismatched_ab_breaks_normalization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD5.bug5b_mismatched_ab_breaks_normalization

-- Pillar FD6: Shortlist Trust (ETD@K) & Singleton-Rescue 2D Pareto Gate (9)
/-- info: 'FDRCert.FD6.fd6a_etd_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_etd_bounds

/-- info: 'FDRCert.FD6.fd6a_shortlist_fdr_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_shortlist_fdr_bounds

/-- info: 'FDRCert.FD6.fd6a_etd_fdr_duality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_etd_fdr_duality

/-- info: 'FDRCert.FD6.fd6a_etd_mono_fdr_anti' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6a_etd_mono_fdr_anti

/-- info: 'FDRCert.FD6.fd6b_singleton_rescue_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6b_singleton_rescue_sound

/-- info: 'FDRCert.FD6.fd6b_consensus_retain_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6b_consensus_retain_sound

/-- info: 'FDRCert.FD6.fd6b_diffuse_noise_abstain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.fd6b_diffuse_noise_abstain

/-- info: 'FDRCert.FD6.bug6a_uncalibrated_etd_exceeds_k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.bug6a_uncalibrated_etd_exceeds_k

/-- info: 'FDRCert.FD6.bug6b_pure_etd_drops_singleton' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD6.bug6b_pure_etd_drops_singleton

-- Pillar FD7: Bayes Prior-Odds Transport, Binomial Thinning & Soft Reranking (9)
/-- info: 'FDRCert.FD7.priorOddsDenom_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.priorOddsDenom_pos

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

/-- info: 'FDRCert.FD7.fd7b_soft_rerank_null_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.fd7b_soft_rerank_null_invariance

/-- info: 'FDRCert.FD7.bug7a_naive_prob_scale_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.bug7a_naive_prob_scale_overflow

/-- info: 'FDRCert.FD7.bug7b_unbounded_hard_filter_drops_cognate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD7.bug7b_unbounded_hard_filter_drops_cognate

-- Pillar FD8: 2-Stage Benjamini–Bogomolov Hierarchical Selective FDR (7)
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

/-- info: 'FDRCert.FD8.bug8a_unadjusted_stage2_inflates_fdr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.bug8a_unadjusted_stage2_inflates_fdr

/-- info: 'FDRCert.FD8.bug8b_overselect_family_breach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.FD8.bug8b_overselect_family_breach

-- Checkers & Golden Vectors (27)
/-- info: 'FDRCert.Checkers.verifyFD1a_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD1a_sound

/-- info: 'FDRCert.Checkers.verifyFD1b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD1b_sound

/-- info: 'FDRCert.Checkers.verifyFD1_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD1_sound

/-- info: 'FDRCert.Checkers.verifyFD2a_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD2a_sound

/-- info: 'FDRCert.Checkers.verifyFD2b_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD2b_sound

/-- info: 'FDRCert.Checkers.verifyFD2_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD2_sound

/-- info: 'FDRCert.Checkers.verifyFD3a_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD3a_sound

/-- info: 'FDRCert.Checkers.verifyFD3b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD3b_sound

/-- info: 'FDRCert.Checkers.verifyFD3_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD3_sound

/-- info: 'FDRCert.Checkers.verifyFD4a_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD4a_sound

/-- info: 'FDRCert.Checkers.verifyFD4b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD4b_sound

/-- info: 'FDRCert.Checkers.verifyFD4_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD4_sound

/-- info: 'FDRCert.Checkers.verifyFD5a_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD5a_sound

/-- info: 'FDRCert.Checkers.verifyFD5b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD5b_sound

/-- info: 'FDRCert.Checkers.verifyFD5_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD5_sound

/-- info: 'FDRCert.Checkers.verifyFD6a_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD6a_sound

/-- info: 'FDRCert.Checkers.verifyFD6b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD6b_sound

/-- info: 'FDRCert.Checkers.verifyFD6_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD6_sound

/-- info: 'FDRCert.Checkers.verifyFD7a_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD7a_sound

/-- info: 'FDRCert.Checkers.verifyFD7b_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD7b_sound

/-- info: 'FDRCert.Checkers.verifyFD7_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD7_sound

/-- info: 'FDRCert.Checkers.verifyFD8a_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD8a_sound

/-- info: 'FDRCert.Checkers.verifyFD8b_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD8b_sound

/-- info: 'FDRCert.Checkers.verifyFD8_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFD8_sound

/-- info: 'FDRCert.Checkers.verifyFDRCertPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFDRCertPipeline_sound

/-- info: 'FDRCert.Checkers.goldenVectors_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.goldenVectors_count

/-- info: 'FDRCert.Checkers.goldenVectors_all_match' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.goldenVectors_all_match
