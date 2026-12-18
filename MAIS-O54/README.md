# MAIS-O54: verification of non-applicability in the original setting

Mathematical credit belongs to Gergely Bérczi (@berczig) and the contributors credited in the [original #44 submission](https://github.com/Math-for-AI-Safety/MAIS/issues/44). This is an independent AI-assisted Lean formalization of the unconditional non-applicability argument, not a claim of authorship or human peer review.

The original question asks whether the constants from MAIS-O53's Conjecture 5.3 are proportional to real block dimension. For any one fixed admissible tolerance and positive initialization scale of the original nonabelian finite-group model, the Lean theorem `MAIS.O53.original_O54_no_normalized_selection_constants` rules out constants satisfying the stated inner-limit, width-limit and sum-to-one requirements simultaneously. It reuses the mixed-neuron obstruction verified in [MAIS #43](https://github.com/Math-for-AI-Safety/MAIS/issues/43#issuecomment-7851074950). This does not refute an alternative conditional or renormalized proportionality statement. The additional initialization laws and conditional training census in the issue are outside this verification.

## Reproduce

First build the [exact pinned O53 project](https://github.com/nuodeng33/mais-lean-verifications/tree/5f69711c33359902680a1c747508ff4bf577038a/MAIS-O53) from source with its supplied replay script under Lean 4.37.0-rc1 and the fixed Mathlib dependencies. Then run

```
bash replay.sh /path/to/mathlib /path/to/O53-replay-output /path/to/new-O54-output /path/to/lean
```

The O54 wrapper is compiled from source with `--trust=0`. The independent replay reused the freshly independently rebuilt O53 limits file and fixed Mathlib cache, not the O54 author's compiled artifacts. The terminal axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
