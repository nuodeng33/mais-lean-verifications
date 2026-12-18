import O53EqualConjugacyClassSize
import Mathlib.GroupTheory.GroupAction.Quotient

namespace O53
open Set
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private theorem conj_inv_right {g x : G} (h : IsConj x g) :
    IsConj x⁻¹ g⁻¹ := by
  obtain ⟨u,hu⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨u, by simpa only [conj_inv] using congrArg Inv.inv hu⟩

noncomputable def inversionEquivClass (g : G) :
    (ConjClasses.mk g).carrier ≃ (ConjClasses.mk g⁻¹).carrier where
  toFun x := ⟨x.val⁻¹, by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    apply conj_inv_right
    simpa only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] using x.property⟩
  invFun x := ⟨x.val⁻¹, by
    have hx : IsConj x.val g⁻¹ := by
      simpa only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] using x.property
    simpa only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, inv_inv]
      using conj_inv_right hx⟩
  left_inv x := Subtype.ext (inv_inv x.val)
  right_inv x := Subtype.ext (inv_inv x.val)

noncomputable def classFinset (g : G) : Finset G :=
  open Classical in (ConjClasses.mk g).carrier.toFinset

theorem mem_classFinset {g x : G} : x ∈ classFinset g ↔ IsConj x g := by
  classical
  simp only [classFinset, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj]

theorem inverse_classes_equal_size (g : G) :
    (classFinset g⁻¹).card = (classFinset g).card := by
  classical
  simpa only [classFinset, Set.toFinset_card] using (Fintype.card_congr (inversionEquivClass g)).symm

theorem class_size_divides_order (g : G) : (classFinset g).card ∣ Fintype.card G := by
  classical
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  rw [ConjAct.orbit_eq_carrier_conjClasses] at h
  refine ⟨Fintype.card (MulAction.stabilizer (ConjAct G) g), ?_⟩
  simpa only [classFinset, Set.toFinset_card] using
    (Fintype.card_congr (ConjAct.toConjAct (G := G)).toEquiv).trans h.symm

#print axioms inverse_classes_equal_size
#print axioms class_size_divides_order
end O53
