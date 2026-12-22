import MAIS.O85.ConvexProjection
import MAIS.O85.CoinLine
import MAIS.O85.ScopeAndInvariance

/-!
# MAIS-O85 Complete Formalization Suite (Lean 4.37.1)

Unified entry point packaging the complete formal verification of the
**MAIS-O85** candidate solution (*A Convex-Hull Projection Criterion for
Max-Margin Misgeneralization*, solving **MAIS-A8 Problem 5.9**):

1. **Theorem 1** (`theorem_1_convex_hull_projection_criterion`):
   Existence and uniqueness of `c₀ = P_C(0)` on `C = conv{z₀, ..., z_{L-1}}`,
   separability equivalence `IsSeparable z ↔ 0 ∉ C ↔ c₀ ≠ 0`, exact unique
   hard-margin solution `wHat = c₀ / ‖c₀‖²`, and probe sign identity
   `sign ⟪wHat, z*⟫ = sign ⟪c₀, z*⟫`.
2. **All Four Coin-Line Feature Families** (for all `L ≥ 3`, the sharp unified
   threshold, and for all `k : ℕ`):
   - Absolute features `(1, p, c)` → `proxy` (`c₀ · z* = 1 > 0`).
   - Relative features `(1, c - p)` → `goal` (`c₀ · z* = 1 - ⌈L/2⌉ < 0`).
   - One-hot features `(e_p, e_c)` → `proxy` (`c₀ · z* = 1/L > 0`).
   - Monomial features `(p^i c^j)_{i+j ≤ k}` → `proxy` (`c₀ · z* ≥ 1 > 0`).
3. **Scope & Invariance**:
   Repeated features, positive example weights, non-separability at `0 ∈ C`,
   inhabited undetermined boundary (`c₀ · z* = 0`), orthogonal invariance, and
   explicit non-orthogonal reparameterization counterexample flipping `goal`
   to `proxy` at `L = 4`.

## Attribution
- Problem: MAIS-O85 / MAIS-A8 Problem 5.9
  (`https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O85.md`)
- Candidate solution: OpenAI Codex & Svyatoslav Novikov (`@kumino`),
  GitHub Issue #13 (`https://github.com/Math-for-AI-Safety/MAIS/issues/13`),
  licensed under CC BY 4.0.
-/

namespace MAIS.O85

open scoped RealInnerProductSpace

/-- Master theorem packaging separability and hard-margin verdicts for all four
coin-line feature families at the sharp unified threshold `L ≥ 3` and every
monomial degree `k : ℕ`, together with the `L = 4` non-orthogonal verdict flip. -/
theorem mais_o85_complete_suite {L : ℕ} (hL : 3 ≤ L) (k : ℕ) :
    (IsSeparable (trainFeatures L psiAbs) ∧
      ∀ w, IsHardMargin (trainFeatures L psiAbs) w →
        0 < ⟪w, probeFeature L psiAbs⟫ ∧
        classify ⟪w, probeFeature L psiAbs⟫ = Verdict.proxy) ∧
    (IsSeparable (trainFeatures L psiRel) ∧
      ∀ w, IsHardMargin (trainFeatures L psiRel) w →
        ⟪w, probeFeature L psiRel⟫ < 0 ∧
        classify ⟪w, probeFeature L psiRel⟫ = Verdict.goal) ∧
    (IsSeparable (trainFeatures L (psiOneHot L)) ∧
      ∀ w, IsHardMargin (trainFeatures L (psiOneHot L)) w →
        0 < ⟪w, probeFeature L (psiOneHot L)⟫ ∧
        classify ⟪w, probeFeature L (psiOneHot L)⟫ = Verdict.proxy) ∧
    (IsSeparable (trainFeatures L (psiMonomial k)) ∧
      ∀ w, IsHardMargin (trainFeatures L (psiMonomial k)) w →
        0 < ⟪w, probeFeature L (psiMonomial k)⟫ ∧
        classify ⟪w, probeFeature L (psiMonomial k)⟫ = Verdict.proxy) ∧
    ((∀ w, IsHardMargin (trainFeatures 4 psiRel) w →
        classify ⟪w, probeFeature 4 psiRel⟫ = Verdict.goal) ∧
      IsSeparable (fun p : Fin 4 => diagScale2 (trainFeatures 4 psiRel p)) ∧
      ∀ w, IsHardMargin (fun p : Fin 4 => diagScale2 (trainFeatures 4 psiRel p)) w →
        0 < ⟪w, diagScale2 (probeFeature 4 psiRel)⟫ ∧
        classify ⟪w, diagScale2 (probeFeature 4 psiRel)⟫ = Verdict.proxy) := by
  have hL1 : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have habs := abs_example_proxy hL1
  have hrel := rel_example_goal hL
  have hoh := oneHot_example_proxy hL2
  have hmono := monomial_example_proxy hL1 k
  have hflip := nonorthogonal_flips_verdict
  refine ⟨⟨habs.1, habs.2.2.2⟩,
    ⟨hrel.1, hrel.2.2.2.2⟩,
    ⟨hoh.1, hoh.2.2.2⟩,
    ⟨hmono.1, ?_⟩,
    ⟨hflip.1, hflip.2.1, hflip.2.2.2.2⟩⟩
  rcases hmono.2 with ⟨_, ⟨_, _, h⟩, _⟩
  exact h

end MAIS.O85
