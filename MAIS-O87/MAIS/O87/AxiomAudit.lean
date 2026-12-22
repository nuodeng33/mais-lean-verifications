import MAIS.O87.Main

/-!
# MAIS-O87 Axiom & Trust Audit

Verifies that every exported theorem of the MAIS-O87 formalization depends ONLY on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`,
zero `native_decide`, and zero custom axioms.

Source: Robert Sneiderman (Robby955), "A negative solution to MAIS-O87",
Math-for-AI-Safety/MAIS Issue #35 (September 2026).
-/

#print axioms MAIS.O87.V_eq_sum_pathProb
#print axioms MAIS.O87.one_sub_V_eq_sum_failed
#print axioms MAIS.O87.one_sub_V_ge_pow_left
#print axioms MAIS.O87.one_sub_V_ge_pow_right
#print axioms MAIS.O87.hasDerivAt_J
#print axioms MAIS.O87.kappa_left_adj_ge
#print axioms MAIS.O87.kappa_right_adj_ge
#print axioms MAIS.O87.Nc_ge_exp
#print axioms MAIS.O87.Pc_le_exp
#print axioms MAIS.O87.P1_le_exp
#print axioms MAIS.O87.exists_lipschitzWith_gradJ
#print axioms MAIS.O87.exists_gradFlow
#print axioms MAIS.O87.gradFlow_unique
#print axioms MAIS.O87.gradFlow_continuous_init
#print axioms MAIS.O87.A_tendsto_atTop
#print axioms MAIS.O87.kappa_tendsto_zero
#print axioms MAIS.O87.left_adj_tendsto_atTop_or_atBot
#print axioms MAIS.O87.right_adj_tendsto_atTop_or_atBot
#print axioms MAIS.O87.not_all_adj_tendsto_atTop
#print axioms MAIS.O87.adj_logits_ge_of_probe_nonneg
#print axioms MAIS.O87.o87_eventual_neg_probe
#print axioms MAIS.O87.o87_prob_tendsto_zero_any_law
#print axioms MAIS.O87.o87_prob_tendsto_zero
#print axioms MAIS.O87.o87_no_uniform_lower_bound
