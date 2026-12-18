import O34SingularPositiveLimit

namespace O34
open Set
noncomputable section

theorem companion_eq_interval_union {l t : ℝ} (hl : 0≤l) (ht : Box l t) :
    Companion l t = Icc l (t-l) ∪ Icc (t+l) (1-l) := by
  ext s
  change (Box l s ∧ l≤|s-t|) ↔ (l≤s ∧ s≤t-l) ∨ (t+l≤s ∧ s≤1-l)
  constructor
  · rintro ⟨hs,h⟩
    by_cases he : s≤t
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
      exact ⟨hs.1,by linarith⟩
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge he))] at h
      exact ⟨by linarith,hs.2⟩
  · rintro (⟨hlo,hhi⟩ | ⟨hlo,hhi⟩)
    · have hs : s-t≤0 := by linarith
      rw [abs_of_nonpos hs]
      exact ⟨⟨hlo,by linarith [ht.2]⟩,by linarith⟩
    · have hs : 0≤s-t := by linarith
      rw [abs_of_nonneg hs]
      exact ⟨⟨by linarith [ht.1],hhi⟩,by linarith⟩

theorem companion_empty_window {l t : ℝ} (hl : 0≤l) (ht : Box l t) :
    Companion l t = ∅ ↔ 1/4<l ∧ 1-2*l<t ∧ t<2*l := by
  rw [companion_eq_interval_union hl ht]
  constructor
  · intro H
    have he := Set.eq_empty_iff_forall_notMem.mp H
    have hL : ¬l≤t-l := fun h => he l (Or.inl ⟨le_rfl,h⟩)
    have hR : ¬t+l≤1-l := fun h => he (1-l) (Or.inr ⟨h,le_rfl⟩)
    push_neg at hL hR
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨_,hL,hR⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    rcases hs with ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ <;> linarith

/-- Include truncated endpoints only if their actual interval is nonempty. -/
def companionEndpoint (l t s : ℝ) : Prop :=
  (l≤t-l ∧ (s=l ∨ s=t-l)) ∨ (t+l≤1-l ∧ (s=t+l ∨ s=1-l))

theorem companion_endpoint_mem {l t s : ℝ} (hl : 0≤l) (ht : Box l t)
    (hs : companionEndpoint l t s) : s ∈ Companion l t := by
  rw [companion_eq_interval_union hl ht]
  rcases hs with ⟨h,rfl | rfl⟩ | ⟨h,rfl | rfl⟩
  · exact Or.inl ⟨le_rfl,h⟩
  · exact Or.inl ⟨h,le_rfl⟩
  · exact Or.inr ⟨le_rfl,h⟩
  · exact Or.inr ⟨h,le_rfl⟩

private theorem distance_dominated_by_endpoint {a b x c : ℝ} (hx : x ∈ Icc a b) :
    ∃ s, (s=a ∨ s=b) ∧ |x-c|≤|s-c| := by
  by_cases h : c≤x
  · refine ⟨b,Or.inr rfl,?_⟩
    exact (abs_of_nonneg (sub_nonneg.mpr h)).trans_le
      ((sub_le_sub_right hx.2 c).trans (le_abs_self _))
  · refine ⟨a,Or.inl rfl,?_⟩
    exact (abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))).trans_le
      ((by linarith [hx.1] : -(x-c)≤ -(a-c)).trans (neg_le_abs _))

theorem companion_endpoint_dominates {l t x : ℝ} (hl : 0≤l) (ht : Box l t)
    (hx : x ∈ Companion l t) (c : ℝ) :
    ∃ s, companionEndpoint l t s ∧ |x-c|≤|s-c| := by
  rw [companion_eq_interval_union hl ht] at hx
  rcases hx with h | h
  · obtain ⟨s,he,hs⟩ := distance_dominated_by_endpoint (c := c) h
    exact ⟨s,Or.inl ⟨h.1.trans h.2,he⟩,hs⟩
  · obtain ⟨s,he,hs⟩ := distance_dominated_by_endpoint (c := c) h
    exact ⟨s,Or.inr ⟨h.1.trans h.2,he⟩,hs⟩

/-- Original regime B radius is the maximum of the four endpoint expressions
after discarding endpoints of empty intervals. -/
theorem singular_B_exact_endpoint_max (g : Bool → Bool → ℝ)
    {l : ℝ} (hl : 0<l) (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l≤g i j) (hn : ∃ i j, g i j≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l) (f : Bool) (hf : rowGap g f=0)
    (hv : rowGap g (!f)≠0) (he : ∃ j, colGap g j≠0)
    (hno : (colGap g false≠0 ∧ colGap g true≠0) ∨ Companion l (x 0)=∅)
    (hnonsingle : Companion l (child x (!f))≠{child x f}) :
    ∃ s, companionEndpoint l (child x (!f)) s ∧
      chartRadius g l x 0=|s-child x f| ∧
      ∀ t, companionEndpoint l (child x (!f)) t → |t-child x f|≤|s-child x f| := by
  have H : Box l (child x (!f)) := by cases f; exact hx.2.2.1; exact hx.2.1
  obtain ⟨r,hr,_,hR,hmax⟩ := singular_positive_zero_radius g hl hg hp hn hx f hf hv he hno hnonsingle
  obtain ⟨s,hs,hle⟩ := companion_endpoint_dominates hl.le H hr (child x f)
  have hsM := companion_endpoint_mem hl.le H hs
  exact ⟨s,hs,hR.trans (hle.antisymm (hmax s hsM)),fun t ht =>
    (hmax t (companion_endpoint_mem hl.le H ht)).trans hle⟩

theorem exact_truncated_endpoint_example :
    Companion (1/5 : ℝ) (13/20) = Icc (1/5 : ℝ) (9/20) ∧
      companionEndpoint (1/5 : ℝ) (13/20) (9/20) ∧
      |(9/20:ℝ)-1/5|=1/4 ∧
      ∀ t ∈ Companion (1/5 : ℝ) (13/20), |t-1/5|≤1/4 := by
  have he : Companion (1/5 : ℝ) (13/20)=Icc (1/5 : ℝ) (9/20) := by
    rw [companion_eq_interval_union (by norm_num) (by norm_num [Box])]
    ext t
    simp only [mem_union,mem_Icc]
    constructor
    · rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
      · exact ⟨hl,by linarith⟩
      · exfalso; linarith
    · intro h
      exact Or.inl ⟨h.1,by linarith [h.2]⟩
  refine ⟨he,Or.inl ⟨by norm_num,Or.inr (by norm_num)⟩,by norm_num,?_⟩
  rw [he]
  intro t ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2]

#print axioms companion_eq_interval_union
#print axioms companion_empty_window
#print axioms singular_B_exact_endpoint_max
#print axioms exact_truncated_endpoint_example
end
end O34
