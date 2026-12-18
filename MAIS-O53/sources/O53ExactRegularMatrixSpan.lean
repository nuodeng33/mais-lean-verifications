import O53RegularMatrixCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {U : Submodule ℝ (G → ℝ)} {d : ℕ}

def realRegularToDual : U →ₗ[ℝ] (U →ₗ[ℝ] ℝ) where
  toFun := realRegularFunctional
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp [realRegularFunctional, Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    simp [realRegularFunctional, Pi.smul_apply,mul_assoc,Finset.mul_sum]

theorem realRegularToDual_surjective : Function.Surjective (realRegularToDual (U:=U)) := by
  classical
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=U)).symm).mp
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro u hu
  have h := congrArg (fun l : U →ₗ[ℝ] ℝ => l u) (LinearMap.mem_ker.mp hu)
  change (∑ x : G, (u : G → ℝ) x * (u : G → ℝ) x) = 0 at h
  have hz : (u : G → ℝ) = 0 := by
    funext x
    have hh : (u : G → ℝ) x * (u : G → ℝ) x ≤ ∑ y : G, (u : G → ℝ) y * (u : G → ℝ) y :=
      Finset.single_le_sum (fun y _ => mul_self_nonneg ((u : G → ℝ) y)) (Finset.mem_univ x)
    rw [h] at hh
    have zz := le_antisymm hh (mul_self_nonneg ((u : G → ℝ) x))
    exact (mul_eq_zero.mp zz).elim id id
  have hu' : u = 0 := Subtype.ext hz
  simp [hu']

theorem exact_regular_coeff_span_equals_original_matrix_span (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) :
    realCoeffSpan hs = MAIS.O53.originalRealCoeffSpan (regularMatrixRepresentation hs b) := by
  refine le_antisymm (actual_regular_coeff_span_le_original_matrix_span hs b) ?_
  apply Submodule.span_le.mpr
  rintro f ⟨⟨i,j⟩,rfl⟩
  let coord : U →ₗ[ℝ] ℝ := b.coord i
  obtain ⟨u,hu⟩ := realRegularToDual_surjective (U:=U) coord
  apply Submodule.subset_span
  refine ⟨u,b j,?_⟩
  funext g
  change regularMatrixRepresentation hs b g i j = ordinaryRealCoeff hs u (b j) g
  rw [regularMatrixRepresentation_entry]
  have h := congrArg (fun l : U →ₗ[ℝ] ℝ => l (regularRestricted U hs g (b j))) hu
  exact h.symm

#print axioms exact_regular_coeff_span_equals_original_matrix_span
end O53
