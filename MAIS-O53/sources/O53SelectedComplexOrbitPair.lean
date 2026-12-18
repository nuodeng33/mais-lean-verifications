import O53ActualRealMatrixIrreducibility

namespace O53
open scoped BigOperators
open MAIS.O53
variable {G : Type*} [Group G] [Fintype G]

theorem exists_two_actual_simple_complex_orbits_with_orthogonal_real_spans
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ (d e : ℕ) (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin e → ℂ)),
      IsSimpleOrder (Subrepresentation σ) ∧ IsSimpleOrder (Subrepresentation τ) ∧
      (∃ x, σ x ≠ σ 1) ∧ (∃ x, τ x ≠ τ 1) ∧
      (∃ f ∈ orbitRealCoeffSpan σ, f 1 > 0) ∧
      (∃ f ∈ orbitRealCoeffSpan τ, f 1 > 0) ∧
      (∀ f ∈ orbitRealCoeffSpan σ, (∑ x : G, f x) = 0) ∧
      (∀ f ∈ orbitRealCoeffSpan τ, (∑ x : G, f x) = 0) ∧
      ∀ f ∈ orbitRealCoeffSpan σ, ∀ k ∈ orbitRealCoeffSpan τ,
        (∑ x : G, f x * k x) = 0 := by
  obtain ⟨U,V,hu,hv,hnu,hnv,hu',hv',horth⟩ :=
    exists_two_nonzero_orthogonal_regular_coefficient_blocks big g hg
  let b := Module.finBasis ℝ U
  let c := Module.finBasis ℝ V
  let ρ := regularMatrixRepresentation hu.2.1 b
  let σ := regularMatrixRepresentation hv.2.1 c
  letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu.1
  letI : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hv.1
  letI : NeZero (Module.finrank ℝ U) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  letI : NeZero (Module.finrank ℝ V) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  letI : Representation.IsIrreducible (originalRealMatrixRep ρ) := regularMatrix_isIrreducible hu b
  letI : Representation.IsIrreducible (originalRealMatrixRep σ) := regularMatrix_isIrreducible hv c
  obtain ⟨W,_,sW,nW,eW⟩ := original_select_nontrivial_simple_complex_orbit ρ (regularMatrix_nontrivial hu b hnu)
  obtain ⟨X,_,sX,nX,eX⟩ := original_select_nontrivial_simple_complex_orbit σ (regularMatrix_nontrivial hv c hnv)
  refine ⟨_,_,restrictedOrbitAction ρ W,restrictedOrbitAction σ X,sW,sX,nW,nX,?_⟩
  rw [← eW,← eX]
  change (∃ f ∈ originalRealCoeffSpan (regularMatrixRepresentation hu.2.1 b), f 1 > 0) ∧ _
  rw [← exact_regular_coeff_span_equals_original_matrix_span hu.2.1 b,
      ← exact_regular_coeff_span_equals_original_matrix_span hv.2.1 c]
  exact ⟨hu',hv',fun _ hk => ordinary_real_coeff_span_is_centered hu hnu hk,
    fun _ hk => ordinary_real_coeff_span_is_centered hv hnv hk,horth⟩

#print axioms exists_two_actual_simple_complex_orbits_with_orthogonal_real_spans
end O53
