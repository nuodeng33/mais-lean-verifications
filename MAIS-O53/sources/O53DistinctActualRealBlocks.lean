import O53TwoRealCharacterDirections

namespace O53
variable {G : Type*} [Group G] [Fintype G]

def RegularIntertwines {U V : Submodule ℝ (G → ℝ)}
    (hu : RegularStable U) (hv : RegularStable V) (T : U →ₗ[ℝ] V) : Prop :=
  ∀ g u, T (regularRestricted U hu g u) = regularRestricted V hv g (T u)

theorem regularCharacter_eq_of_intertwining_equiv {U V : Submodule ℝ (G → ℝ)}
    (hu : RegularStable U) (hv : RegularStable V) (e : U ≃ₗ[ℝ] V)
    (he : RegularIntertwines hu hv e.toLinearMap) (g : G) :
    regularCharacter U hu g = regularCharacter V hv g := by
  have h : e.conj (regularRestricted U hu g) = regularRestricted V hv g := by
    apply LinearMap.ext
    intro v
    change e (regularRestricted U hu g (e.symm v)) = regularRestricted V hv g v
    simpa using he g (e.symm v)
  unfold regularCharacter
  rw [← h, LinearMap.trace_conj']

private theorem nonconstant_has_nontrivial_action {U : Submodule ℝ (G → ℝ)} (h : RegularStable U)
    (n : ¬ InConstantAnd 0 (symmetricRegularCharacter U h)) :
    ∃ g, regularRestricted U h g ≠ 1 := by
  by_contra! htr
  apply n
  refine ⟨2 * (Module.finrank ℝ U : ℝ),0,fun g => ?_⟩
  simp [symmetricRegularCharacter, regularCharacter, htr, LinearMap.trace_one, two_mul]

theorem exists_two_nonisomorphic_nontrivial_real_regular_irreducibles
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ (U V : Submodule ℝ (G → ℝ)) (hu : RegularIrreducible U) (hv : RegularIrreducible V),
      (∃ a, regularRestricted U hu.2.1 a ≠ 1) ∧
      (∃ b, regularRestricted V hv.2.1 b ≠ 1) ∧
      ¬ ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap := by
  obtain ⟨U,V,hu,hv,h₁,h₂⟩ := two_independent_real_character_directions big g hg
  have h₃ : ¬ InConstantAnd 0 (symmetricRegularCharacter V hv.2.1) := by
    rintro ⟨c,d,he⟩
    apply h₂
    refine ⟨c,0,?_⟩
    intro x
    simpa using he x
  refine ⟨U,V,hu,hv,nonconstant_has_nontrivial_action hu.2.1 h₁,
    nonconstant_has_nontrivial_action hv.2.1 h₃,?_⟩
  rintro ⟨e,he⟩
  apply h₂
  refine ⟨0,1,fun x => ?_⟩
  simp only [zero_add,one_mul,symmetricRegularCharacter]
  rw [regularCharacter_eq_of_intertwining_equiv hu.2.1 hv.2.1 e he x,
      regularCharacter_eq_of_intertwining_equiv hu.2.1 hv.2.1 e he x⁻¹]

#print axioms exists_two_nonisomorphic_nontrivial_real_regular_irreducibles
end O53
