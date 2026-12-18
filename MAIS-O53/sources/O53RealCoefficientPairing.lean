import O53RealRegularSchur

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]
variable {U V : Submodule ℝ (G → ℝ)}

theorem inverse_matrix_coefficient_pairing_zero (hu : RegularIrreducible U)
    (hv : RegularIrreducible V)
    (notIso : ¬ ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap)
    (l : U →ₗ[ℝ] ℝ) (m : V →ₗ[ℝ] ℝ) (u : U) (v : V) :
    (∑ g : G, l (regularRestricted U hu.2.1 g⁻¹ u) *
      m (regularRestricted V hv.2.1 g v)) = 0 := by
  let T := l.smulRight v
  have h := averageRegularMap_eq_zero_of_nonisomorphic hu hv notIso T
  have hx := congrArg (fun A : U →ₗ[ℝ] V => m (A u)) h
  simpa [averageRegularMap, T, LinearMap.smulRight_apply, smul_eq_mul] using hx

#print axioms inverse_matrix_coefficient_pairing_zero
end O53
