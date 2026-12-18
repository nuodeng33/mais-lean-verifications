import O53InverseClassPartition

namespace O53
variable {G : Type*} [Group G] [Fintype G]

theorem one_nontrivial_inverse_class_orbit_forces_small_group (g : G)
    (hg : g ≠ 1) (cover : ∀ x : G, x = 1 ∨ IsConj x g ∨ IsConj x g⁻¹) :
    Fintype.card G ≤ 3 := by
  classical
  let A := classFinset g
  let B := classFinset g⁻¹
  have h1A : Disjoint ({1} : Finset G) A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    subst x
    exact hg (isConj_one_right.mp (mem_classFinset.mp hxA))
  have h1B : Disjoint ({1} : Finset G) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    subst x
    exact hg (inv_eq_one.mp (isConj_one_right.mp (mem_classFinset.mp hxB)))
  by_cases H : IsConj g g⁻¹
  · have U : Finset.univ = ({1} : Finset G) ∪ A := by
      ext x
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_singleton, A,
        mem_classFinset]
      rcases cover x with e|w|w
      · exact Or.inl e
      · exact Or.inr w
      · exact Or.inr (w.trans H.symm)
    have eq : Fintype.card G = 1 + 1 * A.card := by
      simpa only [Finset.card_univ,Finset.card_union_of_disjoint h1A,Finset.card_singleton,one_mul] using congrArg Finset.card U
    exact o53_at_most_two_equal_classes _ _ _ eq (class_size_divides_order g) (by decide)
  · have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact H ((mem_classFinset.mp hxA).symm.trans (mem_classFinset.mp hxB))
    have h1AB : Disjoint ({1} : Finset G) (A ∪ B) := Finset.disjoint_union_right.mpr ⟨h1A,h1B⟩
    have U : Finset.univ = ({1} : Finset G) ∪ (A ∪ B) := by
      ext x
      simpa [A,B,mem_classFinset] using cover x
    have hBA : B.card = A.card := inverse_classes_equal_size g
    have eq : Fintype.card G = 1 + 2 * A.card := by
      simpa only [Finset.card_univ,Finset.card_singleton,Finset.card_union_of_disjoint h1AB,Finset.card_union_of_disjoint hAB,
        hBA,two_mul] using congrArg Finset.card U
    exact o53_at_most_two_equal_classes _ _ _ eq (class_size_divides_order g) (by decide)

theorem two_distinct_nontrivial_inverse_class_orbits
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ x : G, x ≠ 1 ∧ ¬ IsConj x g ∧ ¬ IsConj x g⁻¹ := by
  classical
  by_contra H
  push Not at H
  exact (not_le_of_gt big) (one_nontrivial_inverse_class_orbit_forces_small_group g hg
    (fun x => if hx : x = 1 then Or.inl hx else Or.inr (by
      by_cases hc : IsConj x g
      · exact Or.inl hc
      · exact Or.inr (H x hx hc)) ))

#print axioms one_nontrivial_inverse_class_orbit_forces_small_group
#print axioms two_distinct_nontrivial_inverse_class_orbits
end O53
