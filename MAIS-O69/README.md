# MAIS-O69: independent Lean verification

Original mathematical candidate: [MAIS Issue #10](https://github.com/Math-for-AI-Safety/MAIS/issues/10), credited in the submission to OpenAI Codex (construction, drafting, and checking) following a prompt by Svyatoslav Novikov (@kumino), who submitted it. Mathematical credit remains with the original contributors and prior work acknowledged in that submission. The candidate and supplied Lean source are offered under CC BY 4.0. This package independently verifies the supplied formalization, not mathematical authorship, maintainer acceptance, or human peer review.

The scope is the idealized **exact-expectation** estimator in the [original O69 problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O69.md), on the radius-three disk in R², with true standard Gaussian observations and the specified model and Gaussian pin. The verified sharp window for convergence in probability to 1/2 is gamma_n/t_n → 0 and D_n → +∞, for t_n = n/log n, D_n = gamma_n − (1/2)log t_n − log log t_n. The transition D_n → s gives (2+R_s)/(4(1+R_s)), R_s = 2^(−13/4) Gamma(1/4) exp(−s/2). The origin-dominant, comparable pin, and over-localized limits are 1/4, 1/[2(1+c)], and 0 respectively. The endpoint starts with pairwise independent N(0,1) samples, and constructs the actual sample mean; pairwise independence is implied by i.i.d. data. The two-dimensional posterior integrals and sample mean stochastic bound are proved rather than assumed as abstract estimator hypotheses. No finite Monte Carlo or other localization kernel is asserted.

| Claim | Lean declaration |
|---|---|
| Exact empirical loss and model | `MAIS.O69.empiricalLoss_sub_wStar`, `empV_eq_empiricalLoss` |
| Concrete two-chart integral asymptotics | `MAIS.O69.estEmp_satisfies_EstimatorAsymptotics` |
| Probability transport | `MAIS.O69.mais_o69_theorem_1_in_probability` |
| Gaussian sample-mean bound | `MAIS.O69.empiricalSampleMean_isBigOInProb_of_iid_gaussian` |
| Entire claim, canonical temperature | `MAIS.O69.mais_o69_complete_end_to_end_iid_gaussian` |

All nine supplied Lean files plus the two configuration files are unchanged; the added root MAIS.lean is an import-only wrapper.

## Reproduce

- Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib [58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), tag v4.37.1, with its pinned package manifest. Build or obtain matching dependency objects using the official Mathlib cache.
- Run `python3 replay.py /path/to/mathlib /path/to/empty-output /path/to/lean`. It checks the pinned Git checkouts, validates source hashes, and recompiles the supplied sources plus import-only wrapper in an empty project output using --trust=0. If available, leanchecker is then run serially for each supplied module.
- See SOURCE_SHA256SUMS, VERIFICATION.md and replay-logs for the observed independent source rebuild. This is project-source reconstruction against pinned dependencies, not a full rebuild of Lean or Mathlib or a separate external kernel implementation.
