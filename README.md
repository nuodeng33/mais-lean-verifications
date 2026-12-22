# Independent MAIS Lean verifications

This is an independent effort to formalize selected candidate solutions from [Math-for-AI-Safety/MAIS](https://github.com/Math-for-AI-Safety/MAIS). It is not an official MAIS repository and does not represent maintainer or journal acceptance.

Mathematical credit belongs to the original contributors and cited prior work. Each completed entry will identify its exact source and scope, give a separate account of the formalization, and link the relevant MAIS issue. A listed candidate is not a verified result.

## Initial verification queue

- [MAIS-O75, issue #73](https://github.com/Math-for-AI-Safety/MAIS/issues/73) and [PR #74](https://github.com/Math-for-AI-Safety/MAIS/pull/74)
- [MAIS-O63, part (a), issue #22](https://github.com/Math-for-AI-Safety/MAIS/issues/22)
- [MAIS-O68, issue #42](https://github.com/Math-for-AI-Safety/MAIS/issues/42)
- [MAIS-O53, issue #43](https://github.com/Math-for-AI-Safety/MAIS/issues/43)
- [MAIS-O54, issue #44](https://github.com/Math-for-AI-Safety/MAIS/issues/44)
- [MAIS-O41, issue #15](https://github.com/Math-for-AI-Safety/MAIS/issues/15)
- [MAIS-O43, issue #34](https://github.com/Math-for-AI-Safety/MAIS/issues/34)

## Acceptance standard

The formal statement must preserve the source definitions, assumptions, quantifiers, and conclusions. An independent scope check and a clean Lean 4 rebuild from source with pinned dependencies and `--trust=0` are required. No `sorry`, `admit`, or custom axioms are accepted. Completed entries report their actual axiom audit and reproducible commands. A material gap in a candidate is recorded separately rather than hidden by changing the theorem.

## Verified entries

See each package for the exact scope and verification record. In particular, [MAIS-O83, issue #25](MAIS-O83/) contains the independently replayed candidate’s uniform finite-step bound, limit and tie-breaking results.

- [MAIS-O82, issue #26](MAIS-O82/): independently replayed residual divergence, anchored-neuron argument, finite-width bound and Conjecture 5.2 in the prescribed order of limits.

- [MAIS-O87, issue #35](MAIS-O87/): independently replayed eventual strict probe correction for each fixed positive diversity and the Gaussian misgeneralization probability limit zero.

- [MAIS-O85, issue #13](MAIS-O85/): independently replayed convex-hull projection criterion for the leading max-margin direction, four feature families, and scope/invariance results.
