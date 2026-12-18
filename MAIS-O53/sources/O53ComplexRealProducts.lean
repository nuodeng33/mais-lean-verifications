import O53ComplexSchurCoefficients

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Fintype G]

/-- The direct and conjugated complex correlations control all four
ordinary real correlations. -/
theorem real_imag_correlations_zero (f h : G → ℂ)
    (a : ∑ x : G, f x * h x = 0)
    (b : ∑ x : G, star (f x) * h x = 0) :
    (∑ x : G, (f x).re * (h x).re) = 0 ∧
    (∑ x : G, (f x).re * (h x).im) = 0 ∧
    (∑ x : G, (f x).im * (h x).re) = 0 ∧
    (∑ x : G, (f x).im * (h x).im) = 0 := by
  have ar := congrArg Complex.reAddGroupHom a
  have ai := congrArg Complex.imAddGroupHom a
  have br := congrArg Complex.reAddGroupHom b
  have bi := congrArg Complex.imAddGroupHom b
  simp only [map_sum, map_zero, Complex.reAddGroupHom, Complex.imAddGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at ar ai br bi
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms real_imag_correlations_zero
end MAIS.O53

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

/-- Both complex Schur correlation sums imply orthogonality of the
whole original real spaces, not just their generators. -/
theorem orbitRealCoeffSpan_orthogonal_of_two_correlations
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    (a : ∀ i j r s, ∑ g : G, repCoeff σ i j g * repCoeff τ r s g = 0)
    (b : ∀ i j r s, ∑ g : G, star (repCoeff σ i j g) * repCoeff τ r s g = 0)
    {v w : G → ℝ} (hv : v ∈ orbitRealCoeffSpan σ) (hw : w ∈ orbitRealCoeffSpan τ) :
    ∑ g : G, v g * w g = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨⟨i,j,e⟩,rfl⟩
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨⟨r,s,f⟩,rfl⟩
      have z := real_imag_correlations_zero _ _ (a i j r s) (b i j r s)
      cases e <;> cases f
      · exact z.1
      · exact z.2.1
      · exact z.2.2.1
      · exact z.2.2.2
    | zero => simp
    | add u z _ _ U Z => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, U, Z, add_zero]
    | smul c u _ U =>
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ c _]
      rw [← Finset.mul_sum, U, mul_zero]
  | zero => simp
  | add u z _ _ U Z => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, U, Z, add_zero]
  | smul c u _ U =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, U, mul_zero]

#print axioms orbitRealCoeffSpan_orthogonal_of_two_correlations
end MAIS.O53
