import FDRCert

/-!
# VerifyAxioms — Constructive Axiom Audit for FDRCert v1.0.0

Every theorem in the 5-pillar certified multiple-testing, compound-`p` Support-Line local FDR,
ordered sequential fallback, post-selection `p`-carving, and TV-ball composite-null `RIPr`
proof tower depends strictly on `⊆ {propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `bv_decide`, `0` `grind`).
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

-- Checkers & Golden Vectors (18)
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

/-- info: 'FDRCert.Checkers.verifyFDRCertPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.verifyFDRCertPipeline_sound

/-- info: 'FDRCert.Checkers.goldenVectors_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.goldenVectors_count

/-- info: 'FDRCert.Checkers.goldenVectors_all_match' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FDRCert.Checkers.goldenVectors_all_match
