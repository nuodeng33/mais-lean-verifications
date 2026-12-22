# MAIS-O87: independent Lean verification

Original mathematical candidate: [MAIS issue #35](https://github.com/Math-for-AI-Safety/MAIS/issues/35), submitted by R. Sneiderman (@Robby955). The mathematical result and proof belong to the original author and the contributors credited in the submission. This package provides an independent AI-assisted Lean source reverification, not mathematical authorship, maintainer approval, or human peer review.

The verified scope is **Theorem 1 and the negative answer to the original MAIS-O87 question** ([original problem, pinned revision](https://github.com/Math-for-AI-Safety/MAIS/blob/7b23a8a30c0eb0b1d3b55c592ca9554256fc4805/open-problems/MAIS-O87.md)). For each integer L ≥ 4 and fixed 0 < ε ≤ 1, the exact Euclidean return-gradient flow from any finite initial vector has eventually strictly negative probe logit. In particular, the strictly positive probe probability tends to zero for any probability law on finite initial vectors, including independent N(0, σ²) coordinates for σ > 0. Thus no positive uniform long-time lower bound over small positive ε exists. No claim is made about rates, uniform correction time, or the later correction-time manuscript.

| Verified endpoint | Lean declaration |
|---|---|
| Exact derivative of the finite-horizon objective | `MAIS.O87.hasDerivAt_J` |
| Global existence and uniqueness | `MAIS.O87.exists_gradFlow`, `MAIS.O87.gradFlow_unique` |
| All-adjacent-positive divergence excluded | `MAIS.O87.not_all_adj_tendsto_atTop` |
| Strict eventual negative probe | `MAIS.O87.o87_eventual_neg_probe` |
| Limit under arbitrary probability law | `MAIS.O87.o87_prob_tendsto_zero_any_law` |
| Gaussian probability limit | `MAIS.O87.o87_prob_tendsto_zero` |
| No uniform lower bound | `MAIS.O87.o87_no_uniform_lower_bound` |

The model preserves time-zero success, clipped steps, horizon 2L, uniform starting positions, and training coin weights ε/L+(1−ε)1(c=L). The actual derivative, global ODE, and Gaussian measure are proved, not premises. The exclusion theorem uses nonnegativity for the general logit derivatives and the strict estimates for adjacent states; it does not claim a separate formalization of every auxiliary strict inequality for nonadjacent states. The last displayed uniform-lower-bound declaration uses arbitrarily late times; the exact limit-to-zero statement directly implies that the original limsup condition fails.

The five supplied O87 Lean files and two supplied package configuration files are unchanged. The two shared sources (A8 StandardFamily and O83 InitLaw) match the [previous verified O83 revision](https://github.com/nuodeng33/mais-lean-verifications/tree/6fb676155010dcb348ae1f2148de0c472c3eb28b/MAIS-O83). A minimal `MAIS.lean` import-only root was supplied for standalone replay; no mathematical declaration was altered.

## Reproduce

- Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib [`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), tag v4.37.1. Prepare the pinned dependency build from source or matching Mathlib dependency cache.
- Run `python3 replay.py /path/to/mathlib /path/to/empty-output /path/to/lean`. It checks the source hashes and dependency pins and rebuilds each project source using `--trust=0 -j1`. Optional `--dependency-root` selects the matching dependency-only object tree. No project objects may be present there.
- See `SOURCE_SHA256SUMS`, `VERIFICATION.md`, and `verified-replay.log` for the reproducibility evidence. The project is rebuilt from source; this does not rebuild the entire Mathlib library or Lean kernel.
