import O53MinimalOrbitIrreducibilityDraft
import O53OrbitPurityProjection

namespace MAIS.O53
open Matrix
open scoped BigOperators
noncomputable section

theorem original_select_nontrivial_simple_complex_orbit {G : Type*} [Group G] {d : ℕ}
    [NeZero d] (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) :
    ∃ W : Subrepresentation (originalComplexMatrixRep ρ),
      W ≠ ⊥ ∧ IsSimpleOrder (Subrepresentation (restrictedOrbitAction ρ W)) ∧
      (∃ g, restrictedOrbitAction ρ W g ≠ restrictedOrbitAction ρ W 1) ∧
      originalRealCoeffSpan ρ = orbitRealCoeffSpan (restrictedOrbitAction ρ W) := by
  obtain ⟨W,hW,hmin⟩ := select_minimal_nonzero_subrepresentation (originalComplexMatrixRep ρ)
  let U := W.toSubmodule
  have hn : U ≠ ⊥ := by
    intro H
    apply hW
    apply Subrepresentation.toSubmodule_injective
    exact H
  have existsX : ∃ x ∈ U, x ≠ 0 := by
    by_contra hc
    apply hn
    apply (Submodule.eq_bot_iff U).mpr
    intro y hy
    by_contra hn'
    exact hc ⟨y,hy,hn'⟩
  obtain ⟨x,hx,hx0⟩ := existsX
  let σ := restrictedOrbitAction ρ W
  let e := restrictedOrbitCoordinates ρ W
  have stable : ∀ g, ∀ x ∈ U, originalComplexMatrixRep ρ g x ∈ U :=
    fun g x h => W.apply_mem_toSubmodule g h
  have intertwines (g : G) (v : U) :
      e ⟨originalComplexMatrixRep ρ g v,stable g v v.property⟩ = σ g (e v) :=
    (restrictedOrbitAction_intertwines ρ W g v).symm
  refine ⟨W,hW,restrictedOrbitAction_simple_of_minimal ρ W hW hmin,?_,
    original_real_coeff_space_is_exact_complex_orbit_real_span ρ U stable x hx hx0 σ e intertwines⟩
  by_contra hσ
  push_neg at hσ
  obtain ⟨g,hg⟩ := hρ
  apply hg
  ext i j
  obtain ⟨a,u,w,S⟩ := original_real_coefficient_two_matrix_sums ρ U stable x hx hx0 σ e intertwines i j
  have hs (r t : Fin (Module.finrank ℂ U)) : repCoeff σ r t g = repCoeff σ r t 1 := by
    unfold repCoeff
    rw [hσ g]
  have h : (ρ g i j : ℂ) = (ρ 1 i j : ℂ) := by
    rw [S g, S 1]
    simp_rw [hs]
  exact_mod_cast h

theorem finite_channels_share_the_same_actual_selected_nontrivial_block
    {G : Type*} [Group G] {d : ℕ} [NeZero d]
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) (m : ℕ)
    (C : Fin m → Fin 3 → Fin d → Fin d → ℝ) :
    ∃ W : Subrepresentation (originalComplexMatrixRep ρ),
      IsSimpleOrder (Subrepresentation (restrictedOrbitAction ρ W)) ∧
      (∃ g, restrictedOrbitAction ρ W g ≠ restrictedOrbitAction ρ W 1) ∧
      ∀ i j, (fun g => ∑ r, ∑ s, C i j r s * ρ g r s) ∈ orbitRealCoeffSpan (restrictedOrbitAction ρ W) := by
  obtain ⟨W,_,hs,hn,E⟩ := original_select_nontrivial_simple_complex_orbit ρ hρ
  refine ⟨W,hs,hn,fun i j => ?_⟩
  rw [← E]
  let x (r s : Fin d) : G → ℝ := fun g => ρ g r s
  have X (r s : Fin d) : x r s ∈ originalRealCoeffSpan ρ :=
    Submodule.subset_span ⟨(r,s),rfl⟩
  have Q : (∑ r, ∑ s, C i j r s • x r s) ∈ originalRealCoeffSpan ρ :=
    Submodule.sum_mem _ (fun r _ => Submodule.sum_mem _ (fun s _ =>
      (originalRealCoeffSpan ρ).smul_mem _ (X r s)))
  convert Q using 1
  funext g
  simp [x,Finset.sum_apply]

#print axioms original_select_nontrivial_simple_complex_orbit
#print axioms finite_channels_share_the_same_actual_selected_nontrivial_block
end
end MAIS.O53
