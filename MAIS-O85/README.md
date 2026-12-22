# MAIS-O85: independent Lean verification

Original mathematical candidate: [MAIS issue #13](https://github.com/Math-for-AI-Safety/MAIS/issues/13), credited in the submission to OpenAI Codex and Svyatoslav Novikov (@kumino). Mathematical credit belongs to those contributors and the prior work acknowledged in the original submission. The candidate is offered under CC BY 4.0. This package independently rechecks the supplied Lean formalization; it does not claim mathematical authorship, maintainer acceptance, or human peer review.

The scope is the [original O85 leading-order classification problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O85.md). For a nonempty finite training feature family in a real inner-product space, let C be the convex hull and c₀ its unique nearest point to zero. The family is strictly separable exactly when zero is not in C (equivalently c₀ ≠ 0); then the unique minimum-norm hard-margin vector is c₀ divided by its squared norm, and its probe score has the same sign as c₀'s inner product with the probe. A zero score is undetermined at leading order; no residual or new logistic gradient-descent convergence theorem is asserted. The original question takes the known max-margin direction as its starting point.

The original four coin-line feature families are verified: absolute and monomial (L ≥ 1, all degrees k ≥ 0) select proxy, one-hot (L ≥ 2) selects proxy, and relative (L ≥ 3) selects goal. The combined suite covers L ≥ 3. The geometric claims about repeated samples, positive weights, nonseparability, zero-score cases, orthogonal invariance, and the L=4 nonorthogonal verdict reversal are also verified. Positive weights preserve the hard-margin constraint set; this is not a claim about identical gradient-descent trajectories.

| Claim | Lean declaration |
|---|---|
| Projection, separation, unique hard-margin vector, sign identity | `MAIS.O85.theorem_1_convex_hull_projection_criterion` |
| Convex quadratic program over probability simplex | `MAIS.O85.originProj_iff_simplex_min` |
| Four explicit families | `MAIS.O85.abs_example_proxy`, `rel_example_goal`, `oneHot_example_proxy`, `monomial_example_proxy` |
| Scope and invariances | `MAIS.O85.repeated_features_invariance`, `positive_weights_invariance`, `undetermined_regime_inhabited`, `orthogonal_invariance`, `nonorthogonal_flips_verdict` |
| Combined examples | `MAIS.O85.mais_o85_complete_suite` |

The five supplied Lean source files and two package configuration files are unchanged. An import-only MAIS.lean wrapper is supplied to make the package standalone. No mathematical declarations were changed.

## Reproduce

- Lean 4.37.1: `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib [`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), tag v4.37.1; prepare a matching dependency build.
- Run `python3 replay.py /path/to/mathlib /path/to/empty-output /path/to/lean`. It checks the pinned dependencies and source hashes, recompiles from an empty project output with `--trust=0 -j1`, and runs the named axiom audit. Optional `--dependency-root` selects a unified matching dependency-only tree. No cached project objects are accepted.
- See SOURCE_SHA256SUMS, VERIFICATION.md and verified-replay.log. This is project-source reconstruction, not a rebuild of the whole Mathlib library or Lean kernel.
