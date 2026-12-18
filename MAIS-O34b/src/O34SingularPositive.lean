import O34SingularAmbiguity
namespace O34
noncomputable section
open Set
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

theorem one_flat_equal_forward_iff (g : Bool → Bool → ℝ) (a r : ℝ)
    (b u : Bool → ℝ) (f : Bool) (hf : rowGap g f = 0)
    (hv : rowGap g (!f) ≠ 0) (he : ∃ j, colGap g j ≠ 0) :
    (∀ i j, forward g a b i j = forward g r u i j) ↔ r = a ∧ u (!f) = b (!f) := by
  constructor
  · intro H
    have hbv : u (!f) = b (!f) := by
      have hh := H (hard (!f)) .idle
      cases f <;> simp [hard,forward,rootWeight,response,rowGap] at hh hv ⊢ <;>
        exact (hh.resolve_right hv).symm
    obtain ⟨y,hy⟩ := he
    have hh := H .idle (hard y)
    have hR : (r-a)*colGap g y=0 := by
      cases y <;> simp only [colGap,forward,rootWeight,response,hard] at hh ⊢ <;> nlinarith only [hh]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hR).resolve_right hy),hbv⟩
  · rintro ⟨rfl,h⟩ i j
    have hr (x : Bool) : (b x-u x)*rowGap g x = 0 := by
      cases f <;> cases x <;> simp_all
    have hresp (x : Bool) : response (g x false) (g x true) (b x) j =
        response (g x false) (g x true) (u x) j := by
      have hh := hr x
      unfold rowGap at hh
      cases j <;> unfold response <;> nlinarith only [hh]
    unfold forward
    rw [hresp false,hresp true]

def flatReplacement (x : Theta) (f : Bool) (s : ℝ) : Theta :=
  ![x 0, if f then x 1 else s, if f then s else x 2]

theorem flatReplacement_params (x : Theta) (f : Bool) (s : ℝ) :
    flatReplacement x f s 0 = x 0 ∧ child (flatReplacement x f s) f = s ∧
      child (flatReplacement x f s) (!f) = child x (!f) := by
  cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem flatReplacement_feasible {l : ℝ} {x : Theta} (hx : x ∈ thetaSet l)
    (f : Bool) {s : ℝ} (hs : s ∈ Companion l (child x (!f))) :
    flatReplacement x f s ∈ thetaSet l := by
  change ForwardFeasible l (flatReplacement x f s 0) (child (flatReplacement x f s))
  have hh := flatReplacement_params x f s
  rw [hh.1]
  rcases hx with ⟨ha,h0,h1,hgap⟩
  rcases hs with ⟨hS,hgap'⟩
  cases f
  · exact ⟨ha,hS,h1,by simpa [abs_sub_comm,child] using hgap'⟩
  · exact ⟨ha,h0,hS,hgap'⟩

theorem equal_visible_distance (x y : Theta) (f : Bool)
    (ha : y 0 = x 0) (hv : child y (!f) = child x (!f)) :
    ‖y-x‖ = |child y f-child x f| := by
  cases f
  · change child y true = child x true at hv
    have hv' : y 2 = x 2 := hv
    change ‖y-x‖ = |y 1-x 1|
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      intro i
      fin_cases i <;> rw [Real.norm_eq_abs] <;> simp [ha,hv']
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (y-x) 1
  · change child y false = child x false at hv
    have hv' : y 1 = x 1 := hv
    change ‖y-x‖ = |y 2-x 2|
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      intro i
      fin_cases i <;> rw [Real.norm_eq_abs] <;> simp [ha,hv']
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (y-x) 2

private theorem companion_compact (l t : ℝ) : IsCompact (Companion l t) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))

theorem exact_same_zero_fiber_flat (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hx : x ∈ thetaSet l) (f : Bool) (hf : rowGap g f = 0)
    (hv : rowGap g (!f) ≠ 0) (he : ∃ j, colGap g j ≠ 0) :
    {y ∈ thetaSet l | chartF g y = chartF g x} =
      flatReplacement x f '' Companion l (child x (!f)) := by
  ext y
  constructor
  · rintro ⟨hy,H⟩
    obtain ⟨ha,hb⟩ := (one_flat_equal_forward_iff g (x 0) (y 0) (child x) (child y) f hf hv he).1
      (fun i j => (congrFun H (i,j)).symm)
    have hm : child y f ∈ Companion l (child x (!f)) := by
      rw [← hb]
      rcases hy with ⟨_,h0,h1,hd⟩
      cases f
      · exact ⟨h0,by simpa [abs_sub_comm] using hd⟩
      · exact ⟨h1,hd⟩
    refine ⟨child y f,hm,?_⟩
    funext i
    cases f <;> fin_cases i <;> simp [flatReplacement,child] at ha hb ⊢ <;> first | rfl | exact ha.symm | exact hb.symm
  · rintro ⟨s,hs,rfl⟩
    refine ⟨flatReplacement_feasible hx f hs,?_⟩
    funext i
    obtain ⟨ha,_,hb⟩ := flatReplacement_params x f s
    exact ((one_flat_equal_forward_iff g (x 0) _ (child x) _ f hf hv he).2 ⟨ha,hb⟩ i.1 i.2).symm

theorem singular_positive_zero_radius (g : Bool → Bool → ℝ)
    {l : ℝ} (hl : 0 < l) (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l) (f : Bool) (hf : rowGap g f = 0)
    (hv : rowGap g (!f) ≠ 0) (he : ∃ j, colGap g j ≠ 0)
    (hno : (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l (x 0) = ∅)
    (hnonsingle : Companion l (child x (!f)) ≠ {child x f}) :
    ∃ s ∈ Companion l (child x (!f)), 0 < |s-child x f| ∧
      chartRadius g l x 0 = |s-child x f| ∧
      ∀ t ∈ Companion l (child x (!f)), |t-child x f| ≤ |s-child x f| := by
  have hb : child x f ∈ Companion l (child x (!f)) := by
    rcases hx with ⟨_,h0,h1,hd⟩
    cases f
    · exact ⟨h0,by simpa [abs_sub_comm] using hd⟩
    · exact ⟨h1,hd⟩
  have hC := companion_compact l (child x (!f))
  have hc : Continuous (fun t : ℝ => |t-child x f|) := (continuous_id.sub continuous_const).abs
  obtain ⟨s,hs,Hs⟩ := hC.exists_isMaxOn ⟨_,hb⟩ hc.continuousOn
  have hspos : 0 < |s-child x f| := by
    apply abs_pos.mpr
    intro heq
    apply hnonsingle
    ext t
    constructor
    · intro ht
      have hh := Hs ht
      change |t-child x f| ≤ |s-child x f| at hh
      rw [heq,abs_zero] at hh
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    · intro ht
      have h : t = child x f := ht
      rwa [h]
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  have gauge0 (y : Theta) (hy : y ∈ thetaSet l) :
      finitePairGauge (chartF g x) (chartF g y) = 0 ↔ chartF g y = chartF g x := by
    rw [eq_comm (a:=chartF g y)]
    exact exact_gauge_zero_iff _ _ hl
      ⟨(hard i,hard j),by simp [chartF],by simpa [chartF] using hij⟩
      ⟨(hard k,hard r),by simp [chartF],by simpa [chartF] using hkr⟩
      (fun a => ⟨chartF_bound g hl.le hg hx a,chartF_bound g hl.le hg hy a⟩)
  have nonneg (y : Theta) (hy : y ∈ thetaSet l) :
      0 ≤ finitePairGauge (chartF g x) (chartF g y) := by
    have H := exact_gauge_anchored_contrast (chartF g x) (chartF g y) hl
      ⟨(hard i,hard j),by simp [chartF],by simpa [chartF] using hij⟩
      ⟨(hard k,hard r),by simp [chartF],by simpa [chartF] using hkr⟩
      (fun a => ⟨chartF_bound g hl.le hg hx a,chartF_bound g hl.le hg hy a⟩) (hard i,hard j)
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans H
  obtain ⟨η,hη,Hη⟩ := boundary_opposite_positive_gap g hl hg ⟨i,j,hij⟩ ⟨k,r,hkr⟩ hx he hno
  obtain ⟨hsa,_,hsb⟩ := flatReplacement_params x f s
  have hmem : flatReplacement x f s ∈ {y ∈ thetaSet l | chartF g y = chartF g x} := by
    rw [exact_same_zero_fiber_flat g hx f hf hv he]
    exact ⟨s,hs,rfl⟩
  have hval : |s-child x f| ∈ radiusErrors g l x 0 := by
    refine Or.inl ⟨_,⟨hmem.1,((gauge0 _ hmem.1).2 hmem.2).le⟩,?_⟩
    change ‖flatReplacement x f s-x‖ = |s-child x f|
    rw [equal_visible_distance x _ f hsa hsb,(flatReplacement_params x f s).2.1]
  have Hbound : ∀ y ∈ radiusErrors g l x 0, y ≤ |s-child x f| := by
    rintro y (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · have hZ : z ∈ {y ∈ thetaSet l | chartF g y = chartF g x} :=
        ⟨hz.1,(gauge0 z hz.1).1 (le_antisymm hz.2 (nonneg z hz.1))⟩
      rw [exact_same_zero_fiber_flat g hx f hf hv he] at hZ
      obtain ⟨t,ht,rfl⟩ := hZ
      obtain ⟨hA,hB,hC⟩ := flatReplacement_params x f t
      change ‖flatReplacement x f t-x‖ ≤ |s-child x f|
      rw [equal_visible_distance x _ f hA hC,hB]
      exact Hs ht
    · exact ((not_le_of_gt hη) ((Hη z hz.1).trans hz.2)).elim
  exact ⟨s,hs,hspos,le_antisymm (csSup_le ⟨_,hval⟩ Hbound)
    (le_csSup ⟨_,Hbound⟩ hval),fun t ht => Hs ht⟩

#print axioms exact_same_zero_fiber_flat
#print axioms singular_positive_zero_radius
end
end O34
