import MAIS.O85.Main

/-!
# MAIS-O85 Axiom Audit

Prints axioms for all exported theorems in `MAIS.O85.*`.
Verified under `lake env lean --trust=0 MAIS/O85/AxiomAudit.lean`.
-/

#print axioms MAIS.O85.originProj_variational_iff
#print axioms MAIS.O85.originProj_unique
#print axioms MAIS.O85.existsUnique_originProj
#print axioms MAIS.O85.originProj_iff_simplex_min
#print axioms MAIS.O85.isSeparable_iff_zero_not_mem
#print axioms MAIS.O85.isSeparable_iff_originProj_ne_zero
#print axioms MAIS.O85.hardMargin_unique_eq
#print axioms MAIS.O85.sign_hardMargin_probe_eq
#print axioms MAIS.O85.theorem_1_convex_hull_projection_criterion
#print axioms MAIS.O85.probePos_eq_natCeil
#print axioms MAIS.O85.abs_example_proxy
#print axioms MAIS.O85.rel_example_goal
#print axioms MAIS.O85.oneHot_example_proxy
#print axioms MAIS.O85.monomial_example_proxy
#print axioms MAIS.O85.repeated_features_invariance
#print axioms MAIS.O85.positive_weights_invariance
#print axioms MAIS.O85.nonseparable_of_zero_mem_trainHull
#print axioms MAIS.O85.undetermined_regime_inhabited
#print axioms MAIS.O85.orthogonal_invariance
#print axioms MAIS.O85.nonorthogonal_flips_verdict
#print axioms MAIS.O85.mais_o85_complete_suite
