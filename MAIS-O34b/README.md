# MAIS O34(b): Lean 4 reproduction package

The mathematical argument and results are due to **Rob Sneiderman (@Robby955)**.
The package is an independent Lean formalization and reproducibility check,
not a claim of mathematical authorship or official peer review.

- [Original discussion, MAIS #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4)
- [Original manuscript](https://github.com/user-attachments/files/30673028/mais_o34_solution.pdf)
  (SHA-256 `3df8aaa43472ac563e0f58af9265c555ad2f7fe1a0aa4e8665a0fb790abf6db7`)

The formalization covers the mathematical results of part (b), including
common-policy elimination for both graph directions, exact radii and local
asymptotics, the attained seven-variable threshold program, and algebraic
threshold output. It does not verify part (a), the numerical experiments in
§12, finite adaptive query bounds, or global minimality of candidate degrees.

## Reproduce

Install Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`).
Use a Mathlib checkout at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with its
locked dependencies built or populated from its matching cache. From this
package run:

    bash replay.sh /path/to/mathlib

If you already have the pinned O3 donor sources, optionally supply their
directory as a second argument. The script checks all 73 source hashes before
compilation. It recompiles the project and donor from source in a clean
directory with `--trust=0`, then checks the axiom reports. The compilation
does not rebuild Mathlib when its matching cache is used.

The 64 O34 files are bundled. The nine O3 dependency files are **not**
redistributed: the script reads them from their
[canonical fixed source](https://github.com/nuodeng33/open-math-lean-studies/tree/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal)
and verifies their pinned hashes. Neither the original PDF nor third-party
binary artifacts are included.
