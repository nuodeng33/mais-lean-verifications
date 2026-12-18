import O53OrdinaryRealCoeffOrthogonality

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]
variable {U V : Submodule ℝ (G → ℝ)}

theorem realCoeffSpan_has_nonzero (h : RegularIrreducible U) :
    ∃ f ∈ realCoeffSpan h.2.1, f 1 > 0 := by
  classical
  letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h.1
  obtain ⟨u,hu⟩ := exists_ne (0 : U)
  have hu' : (u : G → ℝ) ≠ 0 := by
    intro eq
    exact hu (Subtype.ext eq)
  obtain ⟨x,hx⟩ : ∃ x : G, (u : G → ℝ) x ≠ 0 := by
    by_contra! all
    exact hu' (funext all)
  let f := ordinaryRealCoeff h.2.1 u u
  refine ⟨f,Submodule.subset_span ⟨u,u,rfl⟩,?_⟩
  change 0 < realRegularFunctional u (regularRestricted U h.2.1 1 u)
  rw [regularRestricted_one]
  change 0 < ∑ y : G, (u : G → ℝ) y * (u : G → ℝ) y
  exact Finset.sum_pos' (fun y _ => mul_self_nonneg _) ⟨x,Finset.mem_univ _,mul_self_pos.mpr hx⟩

theorem exists_two_nonzero_orthogonal_regular_coefficient_blocks
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ (U V : Submodule ℝ (G → ℝ)) (hu : RegularIrreducible U) (hv : RegularIrreducible V),
      (∃ a, regularRestricted U hu.2.1 a ≠ 1) ∧
      (∃ b, regularRestricted V hv.2.1 b ≠ 1) ∧
      (∃ f ∈ realCoeffSpan hu.2.1, f 1 > 0) ∧
      (∃ k ∈ realCoeffSpan hv.2.1, k 1 > 0) ∧
      ∀ f ∈ realCoeffSpan hu.2.1, ∀ k ∈ realCoeffSpan hv.2.1,
        (∑ y : G, f y * k y) = 0 := by
  obtain ⟨U,V,hu,hv,h₁,h₂,hne⟩ := exists_two_nonisomorphic_nontrivial_real_regular_irreducibles big g hg
  exact ⟨U,V,hu,hv,h₁,h₂,realCoeffSpan_has_nonzero hu,realCoeffSpan_has_nonzero hv,
    fun _ a _ b => ordinary_real_coefficient_spans_orthogonal hu hv hne a b⟩

#print axioms exists_two_nonzero_orthogonal_regular_coefficient_blocks
end O53
