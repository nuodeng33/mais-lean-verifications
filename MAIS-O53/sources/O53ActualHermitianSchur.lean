import O53InvariantGramMatrix

namespace MAIS.O53
open Matrix
open scoped BigOperators ComplexOrder
variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

noncomputable def coefficientMatrix (σ : Representation ℂ G (Fin d → ℂ)) :
    G →* Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp σ

theorem coefficientMatrix_apply (σ : Representation ℂ G (Fin d → ℂ))
    (g : G) (i j : Fin d) :
    coefficientMatrix σ g i j = repCoeff σ i j g := by
  change LinearMap.toMatrixAlgEquiv' (σ g) i j = _
  have e : Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (σ g)) = σ g :=
    Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _
  have e' := congrArg (fun T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => T (Pi.single j 1) i) e
  simpa [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, repCoeff] using e'

theorem schur_hermitian_matrix_coefficients
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    (different : IsEmpty (Representation.Equiv σ τ))
    (i j : Fin d) (r s : Fin k) :
    ∑ g : G, star (repCoeff σ i j g) * repCoeff τ r s g = 0 := by
  let H := invariantGram (coefficientMatrix σ)
  have entry (g : G) : star (repCoeff σ i j g) =
      ∑ x : Fin d, ∑ y : Fin d, H j x * repCoeff σ x y g⁻¹ * H⁻¹ y i := by
    have u := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j i)
      (invariantGram_adjoint_from_inverse (coefficientMatrix σ) g)
    change ((coefficientMatrix σ g)ᴴ) j i = (H * coefficientMatrix σ g⁻¹ * H⁻¹) j i at u
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_mul, coefficientMatrix_apply] at u
    rw [u,Finset.sum_comm]
  simp_rw [entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have alg (g : G) : H j x * repCoeff σ x y g⁻¹ * H⁻¹ y i * repCoeff τ r s g =
      (H j x * H⁻¹ y i) * (repCoeff σ x y g⁻¹ * repCoeff τ r s g) := by ring
  simp_rw [alg, ← Finset.mul_sum]
  rw [schur_inverse_matrix_coefficients σ τ different, mul_zero]

#print axioms schur_hermitian_matrix_coefficients
end MAIS.O53

namespace MAIS.O53
open Matrix
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

noncomputable def conjugateCoefficientAction
    (σ : Representation ℂ G (Fin d → ℂ)) : Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((RingHom.mapMatrix (starRingEnd ℂ)).toMonoidHom.comp (coefficientMatrix σ))

@[simp] theorem repCoeff_conjugate_action
    (σ : Representation ℂ G (Fin d → ℂ)) (i j : Fin d) (g : G) :
    repCoeff (conjugateCoefficientAction σ) i j g = star (repCoeff σ i j g) := by
  rw [← coefficientMatrix_apply]
  change (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv'
    ((RingHom.mapMatrix (starRingEnd ℂ)) (coefficientMatrix σ g)))) i j = _
  simp [coefficientMatrix_apply]

theorem actual_real_coeff_spaces_orthogonal
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    [Representation.IsIrreducible (conjugateCoefficientAction σ)]
    (different : IsEmpty (Representation.Equiv σ τ))
    (conjDifferent : IsEmpty (Representation.Equiv (conjugateCoefficientAction σ) τ))
    {v w : G → ℝ} (hv : v ∈ orbitRealCoeffSpan σ) (hw : w ∈ orbitRealCoeffSpan τ) :
    ∑ g : G, v g * w g = 0 := by
  apply orbitRealCoeffSpan_orthogonal_of_two_correlations σ τ _ _ hv hw
  · intro i j r s
    simpa only [repCoeff_conjugate_action,star_star] using
      schur_hermitian_matrix_coefficients (conjugateCoefficientAction σ) τ conjDifferent i j r s
  · exact schur_hermitian_matrix_coefficients σ τ different

#print axioms actual_real_coeff_spaces_orthogonal
end MAIS.O53
