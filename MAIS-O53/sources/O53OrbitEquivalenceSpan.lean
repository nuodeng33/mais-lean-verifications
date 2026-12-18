import O53SelectedComplexOrbitPair

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] {d k : ℕ}

/-- Basis changes of a complex representation preserve the full
real coefficient space, not just the character. -/
theorem orbitRealCoeffSpan_le_of_equivariant_equiv
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    (e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g v, e (σ g v) = τ g (e v)) :
    orbitRealCoeffSpan σ ≤ orbitRealCoeffSpan τ := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j,b⟩,rfl⟩
  let L : (Fin k → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp e.symm.toLinearMap
  let u : Fin k → ℂ := e (Pi.single j 1)
  let c (r s : Fin k) := L (Pi.single r 1) * u s
  have rep (g : G) : repCoeff σ i j g = ∑ r, ∑ s, c r s * repCoeff τ r s g := by
    have eq : repCoeff σ i j g = L (τ g u) := by
      change σ g (Pi.single j 1) i = e.symm (τ g (e (Pi.single j 1))) i
      rw [← he, e.symm_apply_apply]
    rw [eq, linear_functional_expand, orbit_coefficient_sum_basis]
  cases b with
  | false =>
    change (fun g => (repCoeff σ i j g).re) ∈ orbitRealCoeffSpan τ
    simp_rw [rep]
    exact orbit_realPart_matrix_sum_mem τ c
  | true =>
    change (fun g => (repCoeff σ i j g).im) ∈ orbitRealCoeffSpan τ
    convert orbit_realPart_matrix_sum_mem τ (fun r s => -Complex.I * c r s) using 1
    ext g
    simp only [mul_assoc, ← Finset.mul_sum, ← rep g, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]
    ring

theorem orbitRealCoeffSpan_eq_of_equivariant_equiv
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    (e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g v, e (σ g v) = τ g (e v)) :
    orbitRealCoeffSpan σ = orbitRealCoeffSpan τ := by
  apply le_antisymm (orbitRealCoeffSpan_le_of_equivariant_equiv σ τ e he)
  apply orbitRealCoeffSpan_le_of_equivariant_equiv τ σ e.symm
  intro g w
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

#print axioms orbitRealCoeffSpan_eq_of_equivariant_equiv
end MAIS.O53
