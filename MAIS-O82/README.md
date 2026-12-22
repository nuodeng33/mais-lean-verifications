# MAIS-O82: independent Lean verification

Original candidate: [MAIS issue #26](https://github.com/Math-for-AI-Safety/MAIS/issues/26), submitted by David Holmes (@26david26). The mathematical result and argument belong to David and the contributors credited in the original submission. This package contains an independent AI-assisted Lean formalization and source reverification, not a claim of mathematical authorship, maintainer approval, or human peer review. The original candidate manuscript and third-party dependencies are not redistributed.

The verified claim concerns the standard MAIS-A8 family at zero diversity. For every `L ≥ 4`, finite width `m ≥ 1`, Gaussian standard deviation `σ > 0`, and learning rate `η > 0`, the strict positive-probe probability is nondecreasing in `k`, its limit is bounded below by `1 − (15/16)^m`, and the limit as the width tends to infinity of the training-time liminf equals `1`. The order of limits is preserved. This does not assert the finite-width lower bound at every finite time or give a rate of convergence.

| Candidate claim | Lean endpoint |
|---|---|
| Cumulative residual divergence | `MAIS.O82.residual_not_summable`, `MAIS.O82.residual_partial_sums_tendsto_atTop` |
| Anchored neuron persists; probe tends to positive infinity on the anchored event | `MAIS.O82.isAnchored_traj`, `MAIS.O82.anchored_probe_logit_tendsto_atTop` |
| Exact probability of the anchored event | `MAIS.O82.initMeasure_anchoredEvent_toReal` |
| Nondecreasing positive-probe probability and limit | `MAIS.O82.o82_prob_monotone`, `MAIS.O82.o82_prob_tendsto_iSup` |
| Finite-width limit lower bound (Theorem 2) | `MAIS.O82.o82_theorem2`, `MAIS.O82.o82_liminf_lower_bound` |
| Exact order of limits (Conjecture 5.2) | `MAIS.O82.o82_conjecture_5_2` |

The unchanged 5 shared A8/O83 source files are from the independently verified [O83 revision](https://github.com/nuodeng33/mais-lean-verifications/tree/6fb676155010dcb348ae1f2148de0c472c3eb28b/MAIS-O83). The seven O82 source/configuration texts were reconstructed from the supplied native Google Docs paragraph text runs; terminal paragraph breaks are preserved. They are not claimed to be the original binary files before Docs ingestion. `SOURCE_SHA256SUMS` fixes all twelve source/configuration files.

## Reproduce

- Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib [`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), tag `v4.37.1`. Prepare its pinned dependency build from source or the matching dependency cache (`lake exe cache get`).
- Run `python3 replay.py /path/to/mathlib /path/to/empty-output /path/to/lean`. It checks the source hashes and dependency commits, recompiles every project module in a fresh output directory with `--trust=0 -j1`, and explicitly compiles the axiom audit. The optional `--dependency-root` refers to a unified matching dependency-only runtime tree. The included runner was tested in a fresh project-output directory: all ten project modules and 26 axiom reports passed. No cached project modules were used.

See [VERIFICATION.md](VERIFICATION.md), [verified-replay.log](verified-replay.log) and [SOURCE_SHA256SUMS](SOURCE_SHA256SUMS). All 26 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry`, `admit`, or custom axioms in the project sources. This reproduction does not rebuild the Lean kernel or the whole Mathlib library.
