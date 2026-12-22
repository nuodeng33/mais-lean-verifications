import MAIS.A8.GradBridge
import MAIS.O82.Main

/-!
# MAIS-O82 Axiom Audit

Verifies that every exported theorem of MAIS-O82 (and its shared MAIS-A8 foundation)
depends strictly on the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`
with zero `sorryAx`, zero `native_decide`, and zero custom axioms.
-/

#print axioms MAIS.A8.hasDerivAt_cloningLoss_a
#print axioms MAIS.A8.hasDerivAt_cloningLoss_u
#print axioms MAIS.A8.gdStep_eq_exact_gd_on_diff_locus
#print axioms MAIS.A8.probe_logit_traj_mono

#print axioms MAIS.O82.neuronNorm_gdStep_le
#print axioms MAIS.O82.neuronNorm_traj_le
#print axioms MAIS.O82.residual_not_summable
#print axioms MAIS.O82.residual_partial_sums_tendsto_atTop

#print axioms MAIS.O82.isAnchored_gdStep
#print axioms MAIS.O82.isAnchored_traj
#print axioms MAIS.O82.anchored_probe_preact_step
#print axioms MAIS.O82.anchored_probe_preact_traj
#print axioms MAIS.O82.anchored_probe_logit_tendsto_atTop
#print axioms MAIS.O82.anchored_eventually_pos

#print axioms MAIS.O82.o82_probe_sign_flips_at_most_once
#print axioms MAIS.O82.o82_prob_monotone
#print axioms MAIS.O82.o82_prob_tendsto_iSup
#print axioms MAIS.O82.initMeasure_anchoredEvent_eq
#print axioms MAIS.O82.initMeasure_anchoredEvent_toReal
#print axioms MAIS.O82.o82_theorem2
#print axioms MAIS.O82.o82_liminf_lower_bound
#print axioms MAIS.O82.o82_conjecture_5_2

#print axioms MAIS.A8.pStar_eq_natCeil_half
#print axioms MAIS.A8.coin_policy_expressible_width_two
#print axioms MAIS.O82.measurableSet_posProbeEvent
#print axioms MAIS.O82.o82_prob_liminf_eq_iSup

