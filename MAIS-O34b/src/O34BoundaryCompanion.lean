import O34RegularRadiusLimit
namespace O34
noncomputable section
open Set

def Companion (l t : ℝ) : Set ℝ := {s | Box l s ∧ l ≤ |s-t|}

theorem companion_singleton_boundary_iff {l t b : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (ht : Box l t) :
    Companion l t = {b} ↔ 1/4 < l ∧
      ((b = l ∧ t = 2*l) ∨ (b = 1-l ∧ t = 1-2*l)) := by
  constructor
  · intro H
    have hb : b ∈ Companion l t := by rw [H]; simp
    have hb' := hb.1
    have hed := hb.2
    have ht0 := ht.1
    have ht1 := ht.2
    by_cases hbt : b ≤ t
    · rw [abs_of_nonpos (sub_nonpos.mpr hbt)] at hed
      have hL : l ∈ Companion l t := by
        refine ⟨⟨le_rfl,by linarith⟩,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr ht0)]
        linarith [hb'.1]
      have hR : t-l ∈ Companion l t := by
        refine ⟨⟨by linarith [hb'.1],by linarith⟩,?_⟩
        rw [show t-l-t = -l by ring,abs_neg,abs_of_pos hl]
      have hE : b = l := by rw [H,mem_singleton_iff] at hL; exact hL.symm
      have hT : t = 2*l := by rw [H,mem_singleton_iff] at hR; linarith
      refine ⟨?_,Or.inl ⟨hE,hT⟩⟩
      by_contra! h4
      have ho : 1-l ∈ Companion l t := by
        refine ⟨⟨by linarith,le_rfl⟩,?_⟩
        rw [abs_of_nonneg (show 0 ≤ 1-l-t by linarith)]
        linarith
      rw [H,mem_singleton_iff] at ho
      linarith
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hbt))] at hed
      have hL : t+l ∈ Companion l t := by
        refine ⟨⟨by linarith,by linarith [hb'.2]⟩,?_⟩
        rw [show t+l-t = l by ring,abs_of_pos hl]
      have hR : 1-l ∈ Companion l t := by
        refine ⟨⟨by linarith,le_rfl⟩,?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
        linarith [hb'.2]
      have hE : b = 1-l := by rw [H,mem_singleton_iff] at hR; exact hR.symm
      have hT : t = 1-2*l := by rw [H,mem_singleton_iff] at hL; linarith
      refine ⟨?_,Or.inr ⟨hE,hT⟩⟩
      by_contra! h4
      have ho : l ∈ Companion l t := by
        refine ⟨⟨le_rfl,by linarith⟩,?_⟩
        rw [abs_of_nonpos (show l-t ≤ 0 by linarith)]
        linarith
      rw [H,mem_singleton_iff] at ho
      linarith
  · rintro ⟨h4,⟨hb,ht'⟩ | ⟨hb,ht'⟩⟩
    · subst b
      subst t
      ext s
      change (Box l s ∧ l ≤ |s-2*l|) ↔ s = l
      constructor
      · rintro ⟨hs,he⟩
        rcases le_total s (2*l) with hc | hc
        · rw [abs_of_nonpos (sub_nonpos.mpr hc)] at he
          linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hc)] at he
          linarith [hs.2]
      · intro hs
        subst s
        refine ⟨⟨le_rfl,by linarith⟩,?_⟩
        rw [show l-2*l = -l by ring,abs_neg,abs_of_pos hl]
    · subst b
      subst t
      ext s
      change (Box l s ∧ l ≤ |s-(1-2*l)|) ↔ s = 1-l
      constructor
      · rintro ⟨hs,he⟩
        rcases le_total s (1-2*l) with hc | hc
        · rw [abs_of_nonpos (sub_nonpos.mpr hc)] at he
          linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hc)] at he
          linarith [hs.2]
      · intro hs
        subst s
        refine ⟨⟨by linarith,le_rfl⟩,?_⟩
        rw [show 1-l-(1-2*l) = l by ring,abs_of_pos hl]

/-- PDF Lemma 8.3, independently of which Bool row is flat. -/
theorem boundary_companion_displacement {l t b t' b' : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (ht : Box l t)
    (H : Companion l t = {b}) (hnew : b' ∈ Companion l t') (ht' : Box l t')
    (hbclose : |b'-b| < (4*l-1)/2) (htclose : |t'-t| < (4*l-1)/2) :
    |b'-b| ≤ |t'-t| := by
  obtain ⟨h4,h | h⟩ := (companion_singleton_boundary_iff hl h3 ht).1 H
  · rcases h with ⟨hb,hte⟩
    subst b
    subst t
    have hB := hnew.1
    have hE := hnew.2
    have htlo := (abs_lt.mp htclose).1
    have hT : b' ≤ t' := by
      by_contra! hh
      rw [abs_of_pos (sub_pos.mpr hh)] at hE
      linarith [hB.2]
    rw [abs_of_nonpos (sub_nonpos.mpr hT)] at hE
    have hP : 0 ≤ b'-l := sub_nonneg.mpr hB.1
    have hQ : 0 ≤ t'-2*l := by linarith
    rw [abs_of_nonneg hP,abs_of_nonneg hQ]
    linarith
  · rcases h with ⟨hb,hte⟩
    subst b
    subst t
    have hB := hnew.1
    have hE := hnew.2
    have hbhi := (abs_lt.mp hbclose).2
    have hbLo := (abs_lt.mp hbclose).1
    have hT : t' ≤ b' := by
      by_contra! hh
      rw [abs_of_neg (sub_neg.mpr hh)] at hE
      linarith [ht'.2]
    rw [abs_of_nonneg (sub_nonneg.mpr hT)] at hE
    have hP : b'-(1-l) ≤ 0 := sub_nonpos.mpr hB.2
    have hQ : t'-(1-2*l) ≤ 0 := by linarith
    rw [abs_of_nonpos hP,abs_of_nonpos hQ]
    linarith

#print axioms companion_singleton_boundary_iff
#print axioms boundary_companion_displacement
end
end O34
