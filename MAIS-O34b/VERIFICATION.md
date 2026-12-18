# Reproduction and scope receipt

- 64 O34(b) Lean modules; 9 source-built O3 dependency modules fetched from the fixed upstream commit.
- An author-side replay and a separate independent clean project replay both exited 0 under Lean 4.24.0 `--trust=0`; 73/73 SHA-256-checked sources, 182 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. Each run reused a matching pinned Mathlib cache, not an independent Mathlib source build.
- The two replay logs were byte-identical; SHA-256: `81e9e214d4da275fa7277eb06f03d4ed25492a61bc02f0248e380f41bae48ff9`.
- Separate scope review checked the printed definitions and theorem statements. For Theorem 5.2, `O34FullClassPolicy.lean` provides the all-mixtures common-policy/gauge equivalence and forward full-class radius; `O34FullClassPolicyDot.lean` records the exact two dot products, attainment and the reverse full-class radius.
- Mathematical results: Rob Sneiderman (@Robby955). Formalization and independent machine replay are separate contributions. This is not a maintainer decision or peer-review report.
