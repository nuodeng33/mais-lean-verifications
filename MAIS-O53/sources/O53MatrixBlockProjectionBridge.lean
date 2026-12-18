import O53ExactRegularMatrixSpan

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]

theorem exists_two_original_matrix_spans_nonzero_centered_and_orthogonal
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ (d e : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (σ : G →* Matrix (Fin e) (Fin e) ℝ),
      (∃ f ∈ MAIS.O53.originalRealCoeffSpan ρ, f 1 > 0) ∧
      (∃ f ∈ MAIS.O53.originalRealCoeffSpan σ, f 1 > 0) ∧
      (∀ f ∈ MAIS.O53.originalRealCoeffSpan ρ, (∑ x : G, f x) = 0) ∧
      (∀ f ∈ MAIS.O53.originalRealCoeffSpan σ, (∑ x : G, f x) = 0) ∧
      ∀ f ∈ MAIS.O53.originalRealCoeffSpan ρ, ∀ k ∈ MAIS.O53.originalRealCoeffSpan σ,
        (∑ x : G, f x * k x) = 0 := by
  obtain ⟨U,V,hu,hv,hnu,hnv,hu',hv',horth⟩ :=
    exists_two_nonzero_orthogonal_regular_coefficient_blocks big g hg
  let b := Module.finBasis ℝ U
  let c := Module.finBasis ℝ V
  refine ⟨_,_, regularMatrixRepresentation hu.2.1 b, regularMatrixRepresentation hv.2.1 c,?_⟩
  rw [← exact_regular_coeff_span_equals_original_matrix_span hu.2.1 b,
      ← exact_regular_coeff_span_equals_original_matrix_span hv.2.1 c]
  exact ⟨hu',hv',fun _ hf => ordinary_real_coeff_span_is_centered hu hnu hf,
    fun _ hf => ordinary_real_coeff_span_is_centered hv hnv hf,horth⟩

#print axioms exists_two_original_matrix_spans_nonzero_centered_and_orthogonal
end O53
