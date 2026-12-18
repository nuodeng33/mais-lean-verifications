# MAIS-O53: independent Lean verification of the main claims

Source: [MAIS #43 and its attached manuscript](https://github.com/Math-for-AI-Safety/MAIS/issues/43), manuscript SHA-256: 693dce9f1747756e316cfefc8efaa1eee690fdc7dec23cbf33399bc1ae0cf32f.

The mathematical result and arguments are credited to Gergely Bérczi (@berczig) and the contributors credited in the original submission. This package contains an independent, AI-assisted Lean formalization and reverification, not a claim of authorship, maintainer approval or peer review. The original manuscript and third-party dependencies are not redistributed here.

| Claim | Lean endpoint |
|---|---|
| Theorem 3.1: high-probability residual bound and full-time limits | original_training_high_probability_every_group; original_limits_of_finite_total_residual |
| Theorems 3.2–3.3: concurrent persistent mixed/pure populations and threshold bands | original_three_claims_high_probability_with_pure_endpoints |
| Corollary 3.4: two obstructions to the conjectured proportions | original_O53_two_obstructions |

The scope is the candidate's main claims, not every ancillary representation dimension formula in Appendix A.1 or the illustrative S3 calculations in Section 8.1. As in the original submission, this does not prove that fixed-width inner limits exist or that the integrated residual tends to zero as width grows.

## Reproduce
1. Use Lean 4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321.
2. Check out [Mathlib at 31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8); fetch the pinned dependencies with its Lake manifest. From this checkout run `lake exe cache get` or build dependencies from source.
3. Run `python3 replay.py /path/to/mathlib /path/to/new-output /path/to/lean`. This validates the 123 source hashes, rebuilds every O53 module from source with `--trust=0`, and checks all printed axiom reports. Pinned compiled Mathlib dependency files may be used, but no cached O53 module is accepted. The runner does not rebuild the Lean kernel.
