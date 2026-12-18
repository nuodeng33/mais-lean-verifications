import O53OrbitConjugateSpan

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

noncomputable def blockTransfer
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    (T : (Fin d → ℂ) →ₗ[ℂ] (Fin k → ℂ)) : Representation.IntertwiningMap σ τ where
  toLinearMap := ∑ g : G, (τ g).comp (T.comp (σ g⁻¹))
  isIntertwining' := by
    intro x
    apply LinearMap.ext
    intro v
    funext j
    change (∑ g : G, (τ g).comp (T.comp (σ g⁻¹))) (σ x v) j =
      (τ x ((∑ g : G, (τ g).comp (T.comp (σ g⁻¹))) v)) j
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.sum_apply]
    rw [← Equiv.sum_comp (Equiv.mulLeft x)
      (fun g => τ g (T (σ g⁻¹ (σ x v))) j)]
    apply Finset.sum_congr rfl
    intro g _
    change τ (x*g) (T (σ (x*g)⁻¹ (σ x v))) j = _
    have H : σ (x*g)⁻¹ (σ x v) = σ g⁻¹ v := by
      rw [← mul_apply_eq_comp, ← map_mul]
      simp [mul_assoc]
    rw [H,map_mul,mul_apply_eq_comp]

theorem schur_inverse_matrix_coefficients
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    (different : IsEmpty (Representation.Equiv σ τ))
    (i j : Fin d) (r s : Fin k) :
    ∑ g : G, repCoeff σ i j g⁻¹ * repCoeff τ r s g = 0 := by
  letI := different
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    (LinearMap.proj i).smulRight (Pi.single s 1)
  have z : blockTransfer σ τ T = 0 := Subsingleton.elim _ _
  have ev := congrArg (fun f : Representation.IntertwiningMap σ τ => f (Pi.single j 1) r) z
  change (∑ g : G, (τ g).comp (T.comp (σ g⁻¹))) (Pi.single j 1) r = 0 at ev
  simpa only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    T, LinearMap.smulRight_apply, LinearMap.proj_apply, map_smul, Pi.smul_apply, smul_eq_mul, repCoeff]
    using ev

#print axioms schur_inverse_matrix_coefficients
end MAIS.O53
