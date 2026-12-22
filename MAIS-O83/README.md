# MAIS-O83: independent Lean verification

Original candidate: [MAIS issue #25](https://github.com/Math-for-AI-Safety/MAIS/issues/25), submitted by David Holmes (@26david26). The mathematical result and argument belong to David and the contributors credited in that submission. This package contains an independent AI-assisted Lean formalization and source reverification, not a claim of mathematical authorship, maintainer approval, or human peer review. The original candidate manuscript and third-party dependencies are not redistributed.

The verified claim is the negative resolution in the standard MAIS-A8 family: for every finite line length `L ≥ 4`, width `m ≥ 1`, Gaussian standard deviation `σ > 0`, learning rate `η > 0`, and step `k`, the negative-probe probability is at most `1/2 − 2^{−(m+1)} < 1/2`. This uses the absolute encoding, independent Gaussian initialization, zero-diversity cloning loss, simultaneous full-batch gradient updates, and the backpropagation convention at ReLU zero. No restriction to training success or small steps is imposed.

| Candidate claim | Lean endpoint |
|---|---|
| Exact initialization zero and negative mass | `MAIS.O83.initMeasure_probe_zero_eq`, `MAIS.O83.initMeasure_probe_neg_toReal` |
| Uniform finite-step bound (Theorem 2) | `MAIS.O83.o83_theorem2_bound` |
| Antitone probabilities and convergence | `MAIS.O83.o83_prob_antitone`, `MAIS.O83.o83_prob_converges` |
| No coin-lover (Corollary 3) | `MAIS.O83.o83_no_coin_lover` |
| Uniform tie credit (Remark 5) | `MAIS.O83.o83_tie_credit_step_zero`, `MAIS.O83.o83_tie_credit_le_half` |

The formalization includes a gradient bridge on the differentiable locus, with the explicit prescribed backpropagation convention outside that locus. The main theorem applies to the whole trajectory, not only differentiable steps. The mathematical mechanism is nesting of the negative-probe events; it does not require the sign to stay unchanged when a negative logit reaches zero or becomes positive.

## Reproduce

- Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib [`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), the `v4.37.1` tag. Use the pinned Lake manifest and build its dependencies from source, or obtain its matching dependency cache (`lake exe cache get`).
- Run `python3 replay.py /path/to/mathlib /path/to/empty-output /path/to/lean`. It checks the source hashes and dependency commits, recompiles all seven supplied Lean files in a fresh output directory using `--trust=0 -j1`, and explicitly compiles the axiom audit. An optional `--dependency-root` points to a unified matching dependency-only runtime tree. This runner was itself tested against the pinned dependency tree with a new output directory; no cached MAIS module was used.

See [VERIFICATION.md](VERIFICATION.md), [verified-replay.log](verified-replay.log), and [SOURCE_SHA256SUMS](SOURCE_SHA256SUMS). All 21 reviewed declarations report only `propext`, `Classical.choice`, and `Quot.sound`. There were no `sorry`, `admit`, or custom axioms in the project sources. The reproduction does not rebuild the Lean kernel and makes no claim of a source rebuild of the entire Mathlib library.
