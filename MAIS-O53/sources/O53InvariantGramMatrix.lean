import O53ComplexRealProducts
import Mathlib.Analysis.Matrix.PosDef

namespace MAIS.O53
open scoped BigOperators ComplexOrder
open Matrix
variable {G : Type*} [Group G] [Fintype G] {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

noncomputable def invariantGram (ρ : G →* M) : M :=
  ∑ g : G, (ρ g)ᴴ * ρ g

theorem invariantGram_posDef (ρ : G →* M) : (invariantGram ρ).PosDef := by
  classical
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro g _
  apply Matrix.PosDef.conjTranspose_mul_self
  intro v w hv
  have hv' := congrArg (fun w => ρ g⁻¹ *ᵥ w) hv
  simpa [Matrix.mulVec_mulVec, ← map_mul] using hv'

theorem invariantGram_invariant (ρ : G →* M) (g : G) :
    (ρ g)ᴴ * invariantGram ρ * ρ g = invariantGram ρ := by
  classical
  simp only [invariantGram, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ x : G, (ρ (x*g))ᴴ * ρ (x*g) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [map_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = ∑ x : G, (ρ x)ᴴ * ρ x := Equiv.sum_comp (Equiv.mulRight g) (fun x : G => (ρ x)ᴴ * ρ x)

theorem invariantGram_adjoint_from_inverse (ρ : G →* M) (g : G) :
    (ρ g)ᴴ = invariantGram ρ * ρ g⁻¹ * (invariantGram ρ)⁻¹ := by
  have a := congrArg (fun X => X * ρ g⁻¹) (invariantGram_invariant ρ g)
  have b : (ρ g)ᴴ * invariantGram ρ = invariantGram ρ * ρ g⁻¹ := by
    simpa [Matrix.mul_assoc,← map_mul] using a
  have c := congrArg (fun X => X * (invariantGram ρ)⁻¹) b
  have di : IsUnit (invariantGram ρ).det := (Matrix.isUnit_iff_isUnit_det _).mp (invariantGram_posDef ρ).isUnit
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ di] using c

#print axioms invariantGram_adjoint_from_inverse
end MAIS.O53
