import O53OrbitEquivalenceSpan

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] {d k : ℕ}

theorem orbitRealCoeffSpan_le_of_conjugate_coeff
    (σ τ : Representation ℂ G (Fin d → ℂ))
    (h : ∀ i j g, repCoeff σ i j g = star (repCoeff τ i j g)) :
    orbitRealCoeffSpan σ ≤ orbitRealCoeffSpan τ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j,b⟩,rfl⟩
  cases b with
  | false =>
    change (fun g => (repCoeff σ i j g).re) ∈ orbitRealCoeffSpan τ
    simp_rw [h, Complex.star_def, Complex.conj_re]
    exact Submodule.subset_span ⟨(i,j,false), rfl⟩
  | true =>
    change (fun g => (repCoeff σ i j g).im) ∈ orbitRealCoeffSpan τ
    simp_rw [h, Complex.star_def, Complex.conj_im]
    exact (orbitRealCoeffSpan τ).neg_mem (Submodule.subset_span ⟨(i,j,true), rfl⟩)

theorem orbitRealCoeffSpan_eq_of_conjugate_coeff
    (σ τ : Representation ℂ G (Fin d → ℂ))
    (h : ∀ i j g, repCoeff σ i j g = star (repCoeff τ i j g)) :
    orbitRealCoeffSpan σ = orbitRealCoeffSpan τ := by
  apply le_antisymm (orbitRealCoeffSpan_le_of_conjugate_coeff σ τ h)
  apply orbitRealCoeffSpan_le_of_conjugate_coeff τ σ
  intro i j g
  rw [h, star_star]

theorem orthogonal_nonzero_orbit_spans_ne [Fintype G]
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    (hn : ∃ f ∈ orbitRealCoeffSpan σ, f 1 > 0)
    (ho : ∀ f ∈ orbitRealCoeffSpan σ, ∀ k ∈ orbitRealCoeffSpan τ,
      (∑ x : G, f x * k x) = 0) : orbitRealCoeffSpan σ ≠ orbitRealCoeffSpan τ := by
  classical
  intro eq
  obtain ⟨f,hf,hpos⟩ := hn
  have hf' : f ∈ orbitRealCoeffSpan τ := eq ▸ hf
  have hle : f 1 * f 1 ≤ ∑ x : G, f x * f x :=
    Finset.single_le_sum (fun x _ => mul_self_nonneg (f x)) (Finset.mem_univ 1)
  rw [ho f hf f hf'] at hle
  exact (not_le_of_gt (mul_pos hpos hpos)) hle

#print axioms orbitRealCoeffSpan_eq_of_conjugate_coeff
#print axioms orthogonal_nonzero_orbit_spans_ne
end MAIS.O53
