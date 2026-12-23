/-
Axiom Audit for MAIS-O69 (MAIS-A6 Problem 6.1, GitHub Issue #10) — v3 Complete End-to-End.
Verifies that every exported theorem across all 8 substantive modules depends
strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorryAx` or custom axioms.
-/

import MAIS.O69.ModelAndBounds
import MAIS.O69.LaplaceIntegrals
import MAIS.O69.WindowAndRegimes
import MAIS.O69.LineAndTailLaplace
import MAIS.O69.OriginLaplace
import MAIS.O69.ProbabilityLift
import MAIS.O69.GaussianSampleBridge
import MAIS.O69.Main

-- ModelAndBounds
#print axioms MAIS.O69.K_eq_zero_iff
#print axioms MAIS.O69.empiricalLoss_sub_wStar
#print axioms MAIS.O69.complete_square_identity
#print axioms MAIS.O69.empirical_fluctuation_lower_bound
#print axioms MAIS.O69.K_ge_r8_div_8
#print axioms MAIS.O69.distSqToStar_ge_one_sub_two_r
#print axioms MAIS.O69.young_r8_bound
#print axioms MAIS.O69.uniform_suppression_potential_bound
#print axioms MAIS.O69.rescaled_potential_pos_of_ne_wStar

-- LaplaceIntegrals
#print axioms MAIS.O69.gaussian_1d_integral
#print axioms MAIS.O69.gaussian_1d_second_moment
#print axioms MAIS.O69.lineModelZ_eq
#print axioms MAIS.O69.lineModelN_div_Z
#print axioms MAIS.O69.originModelZ_eq
#print axioms MAIS.O69.originModelN_eq
#print axioms MAIS.O69.originModelN_div_Z
#print axioms MAIS.O69.chart_ratio_exact

-- WindowAndRegimes
#print axioms MAIS.O69.ratio_eq_exp_B
#print axioms MAIS.O69.chart_ratio_eq_ratioCoeff_exp_B
#print axioms MAIS.O69.transition_ratio_tendsto
#print axioms MAIS.O69.B_tendsto_atTop_of_D_and_O_log
#print axioms MAIS.O69.D_tendsto_atBot_implies_O_log_and_B_atBot
#print axioms MAIS.O69.uniform_suppression_tendsto_zero
#print axioms MAIS.O69.theorem_1_leakage_transition
#print axioms MAIS.O69.theorem_1_origin_dominance
#print axioms MAIS.O69.theorem_1_comparable_pin
#print axioms MAIS.O69.theorem_1_overlocalized
#print axioms MAIS.O69.theorem_1_sharp_window_iff

-- LineAndTailLaplace
#print axioms MAIS.O69.empV_eq_empiricalLoss
#print axioms MAIS.O69.Z_emp_Theta_eq_sum
#print axioms MAIS.O69.N_emp_Theta_eq_sum
#print axioms MAIS.O69.lineChart_Z_asymp
#print axioms MAIS.O69.lineChart_N_asymp
#print axioms MAIS.O69.tail1_Z_negligible
#print axioms MAIS.O69.tail1_N_negligible
#print axioms MAIS.O69.tail2_Z_negligible
#print axioms MAIS.O69.tail2_N_negligible

-- OriginLaplace
#print axioms MAIS.O69.integral_2d_originZ
#print axioms MAIS.O69.integral_2d_originN
#print axioms MAIS.O69.originChart_Z_asymp_log
#print axioms MAIS.O69.originChart_N_asymp_log
#print axioms MAIS.O69.originChart_uniform_suppression_negligible
#print axioms MAIS.O69.originChart_linear_gamma_negligible
#print axioms MAIS.O69.estEmp_satisfies_EstimatorAsymptotics

-- ProbabilityLift
#print axioms MAIS.O69.tendstoInMeasure_sqrt_mul_of_bigO
#print axioms MAIS.O69.uniform_estEmp_of_deterministic
#print axioms MAIS.O69.tendstoInMeasure_estEmp_of_deterministic
#print axioms MAIS.O69.deterministic_witness_of_tendstoInMeasure
#print axioms MAIS.O69.mais_o69_theorem_1_in_probability
#print axioms MAIS.O69.canonicalTemp_tendsto_atTop
#print axioms MAIS.O69.canonicalTemp_div_n_tendsto_zero
#print axioms MAIS.O69.mais_o69_theorem_1_canonical_temp

-- GaussianSampleBridge
#print axioms MAIS.O69.empiricalSampleMean_eq_sampleMean
#print axioms MAIS.O69.memLp_two_of_gaussian
#print axioms MAIS.O69.integral_eq_zero_of_gaussian
#print axioms MAIS.O69.variance_eq_one_of_gaussian
#print axioms MAIS.O69.empiricalSampleMean_isBigOInProb_of_iid_gaussian
#print axioms MAIS.O69.mais_o69_theorem_1_iid_gaussian
#print axioms MAIS.O69.mais_o69_theorem_1_iid_gaussian_canonical_temp

-- Main
#print axioms MAIS.O69.twoChartModelEst_eq
#print axioms MAIS.O69.mais_o69_theorem_1_suite
#print axioms MAIS.O69.mais_o69_theorem_1_deterministic_concrete
#print axioms MAIS.O69.mais_o69_theorem_1_end_to_end
#print axioms MAIS.O69.mais_o69_complete_end_to_end_iid_gaussian
