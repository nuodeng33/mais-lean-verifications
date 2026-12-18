import O53SymmetricCharacterCompleteness

namespace O53
variable {G : Type*} [Group G] [Fintype G]

def InConstantAnd (k f : G → ℝ) : Prop :=
  ∃ c d : ℝ, ∀ x, f x = c + d * k x

theorem exists_real_character_outside_constant_and
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) (k : G → ℝ) :
    ∃ (U : Submodule ℝ (G → ℝ)) (h : RegularIrreducible U),
      ¬ InConstantAnd k (symmetricRegularCharacter U h.2.1) := by
  classical
  by_contra! all
  apply no_single_generator_with_constants big g hg k
  intro f hf
  let e := EuclideanSpace.equiv G ℝ
  have hmem : e.symm f ∈ Submodule.span ℝ (symmetricRealCharacterSet (G:=G)) := by
    rw [symmetric_real_characters_span]
    change SymmetricClassFunction (e (e.symm f))
    rw [e.apply_symm_apply]
    exact hf
  have hspan {v : EuclideanSpace ℝ G} (hv : v ∈ Submodule.span ℝ
      (symmetricRealCharacterSet (G:=G))) : InConstantAnd k (e v) := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U,h,rfl⟩ := hx
      change InConstantAnd k (e (e.symm (symmetricRegularCharacter U h.2.1)))
      rw [e.apply_symm_apply]
      exact all U h
    | zero => exact ⟨0,0,by simp [e]⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨c,d,hc⟩ := ihx
      obtain ⟨a,b,ha⟩ := ihy
      refine ⟨c+a,d+b,fun z => ?_⟩
      simp only [map_add, Pi.add_apply, hc z, ha z]
      ring
    | smul r x hx ih =>
      obtain ⟨c,d,hc⟩ := ih
      refine ⟨r*c,r*d,fun z => ?_⟩
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hc z]
      ring
  have h := hspan hmem
  rw [e.apply_symm_apply] at h
  exact h

theorem two_independent_real_character_directions
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ (U V : Submodule ℝ (G → ℝ)) (hu : RegularIrreducible U) (hv : RegularIrreducible V),
      ¬ InConstantAnd 0 (symmetricRegularCharacter U hu.2.1) ∧
      ¬ InConstantAnd (symmetricRegularCharacter U hu.2.1)
        (symmetricRegularCharacter V hv.2.1) := by
  obtain ⟨U, hu, h₁⟩ := exists_real_character_outside_constant_and big g hg 0
  obtain ⟨V, hv, h₂⟩ := exists_real_character_outside_constant_and big g hg
    (symmetricRegularCharacter U hu.2.1)
  exact ⟨U,V,hu,hv,h₁,h₂⟩

#print axioms two_independent_real_character_directions
end O53
