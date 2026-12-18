import O34SingularPositive
namespace O34
noncomputable section
open Set Filter
open scoped Topology
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩
private theorem singular_gap_from_compact (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 < l)
    (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, l ≤ g x y) (hn : ∃ x y, g x y ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l)
    {K : Set Theta} (hc : IsCompact K) (F : Theta → Prof → ℝ) (hF : Continuous F)
    (hbound : ∀ y ∈ K, ∀ i, F y i ∈ Icc (-1:ℝ) 1)
    (hanchor : ∀ y ∈ K, ∀ s t, F y (hard s,hard t) = g s t)
    (hne : ∀ y ∈ K, F y ≠ chartF g x) :
    ∃ η > 0, ∀ y ∈ K, η ≤ finitePairGauge (chartF g x) (F y) := by
  by_cases hK : K.Nonempty
  · have hcont : Continuous (fun y => ‖F y-chartF g x‖) :=
      (hF.sub continuous_const).norm
    obtain ⟨y₀,hy₀,H⟩ := hc.exists_isMinOn hK hcont.continuousOn
    let k := l/(4*(1+l))
    have hk : 0 < k := by dsimp [k]; positivity
    have hp0 : 0 < ‖F y₀-chartF g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne y₀ hy₀))
    refine ⟨k*‖F y₀-chartF g x‖,mul_pos hk hp0,?_⟩
    intro y hy
    have hcoord (i : Prof) : k*|(F y-chartF g x) i| ≤ finitePairGauge (chartF g x) (F y) := by
      obtain ⟨s,t,hs⟩ := hp
      obtain ⟨u,v,hu⟩ := hn
      have hp' : ∃ i, chartF g x i = F y i ∧ l ≤ chartF g x i :=
        ⟨(hard s,hard t),by simp [chartF,hanchor y hy s t], by simpa [chartF] using hs⟩
      have hn' : ∃ i, chartF g x i = F y i ∧ chartF g x i ≤ -l :=
        ⟨(hard u,hard v),by simp [chartF,hanchor y hy u v], by simpa [chartF] using hu⟩
      have he := exact_gauge_anchored_contrast (chartF g x) (F y) hl hp' hn'
        (fun i => ⟨chartF_bound g hl.le hg hx i,hbound y hy i⟩) i
      simpa [k,Pi.sub_apply,abs_sub_comm] using he
    have H0 : 0 ≤ finitePairGauge (chartF g x) (F y)/k := by
      apply div_nonneg _ hk.le
      exact (mul_nonneg hk.le (abs_nonneg _)).trans (hcoord (.hard0,.hard0))
    have Hnorm : ‖F y-chartF g x‖ ≤ finitePairGauge (chartF g x) (F y)/k := by
      apply (pi_norm_le_iff_of_nonneg H0).2
      intro i
      rw [Real.norm_eq_abs]
      apply (le_div_iff₀ hk).2
      simpa [mul_comm] using hcoord i
    have hp' := mul_le_mul_of_nonneg_left (H hy) hk.le
    exact hp'.trans (by simpa [mul_comm] using (le_div_iff₀ hk).1 Hnorm)
  · exact ⟨1,zero_lt_one,fun y hy => (hK ⟨y,hy⟩).elim⟩

theorem singular_positive_radius_right_limit (g : Bool → Bool → ℝ)
    {l : ℝ} (hl : 0 < l) (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l) (f : Bool) (hf : rowGap g f = 0)
    (hv : rowGap g (!f) ≠ 0) (he : ∃ j, colGap g j ≠ 0)
    (hno : (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l (x 0) = ∅)
    (hnonsingle : Companion l (child x (!f)) ≠ {child x f}) :
    0 < chartRadius g l x 0 ∧
    ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 ≤ δ n) →
      Tendsto (fun n => chartRadius g l x (δ n)) atTop (𝓝 (chartRadius g l x 0)) := by
  obtain ⟨s,hs,hspos,hR,Hmax⟩ := singular_positive_zero_radius g hl hg hp hn hx f hf hv he hno hnonsingle
  refine ⟨hR.symm ▸ hspos,?_⟩
  intro δ hd hd0
  obtain ⟨η,hη,Hη⟩ := boundary_opposite_positive_gap g hl hg hp hn hx he hno
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  let y := flatReplacement x f s
  have hyEq : y ∈ {y ∈ thetaSet l | chartF g y = chartF g x} := by
    rw [exact_same_zero_fiber_flat g hx f hf hv he]
    exact ⟨s,hs,rfl⟩
  have hy : y ∈ thetaSet l := hyEq.1
  have hG : finitePairGauge (chartF g x) (chartF g y) = 0 := by
    exact (exact_gauge_zero_iff _ _ hl
      ⟨(hard i,hard j),by simp [chartF],by simpa [chartF] using hij⟩
      ⟨(hard k,hard r),by simp [chartF],by simpa [chartF] using hkr⟩
      (fun i => ⟨chartF_bound g hl.le hg hx i,chartF_bound g hl.le hg hy i⟩)).2 hyEq.2.symm
  have hyD : ‖y-x‖ = chartRadius g l x 0 := by
    obtain ⟨hA,hB,hC⟩ := flatReplacement_params x f s
    rw [equal_visible_distance x y f hA hC,hB,hR]
  have hmem (t : ℝ) (ht : 0 ≤ t) : chartRadius g l x 0 ∈ radiusErrors g l x t :=
    Or.inl ⟨y,⟨hy,hG.le.trans ht⟩,hyD⟩
  have hbound (t : ℝ) : BddAbove (radiusErrors g l x t) := by
    obtain ⟨B,hB⟩ := ((thetaSet_compact l).image
      ((continuous_id.sub continuous_const).norm : Continuous (fun y : Theta => ‖y-x‖))).bddAbove
    refine ⟨max B 1,?_⟩
    rintro u (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact (hB ⟨y,hy.1,rfl⟩).trans (le_max_left _ _)
    · exact le_max_right _ _
  apply tendsto_order.2
  constructor
  · intro z hz
    exact hd0.mono fun n hn => hz.trans_le (le_csSup (hbound (δ n)) (hmem (δ n) hn))
  · intro z hz
    let R := chartRadius g l x 0
    let S := (R+z)/2
    have hRS : R < S := by dsimp [S]; linarith
    have hSz : S < z := by dsimp [S]; linarith
    let K := thetaSet l ∩ {u : Theta | S ≤ ‖u-x‖}
    have hC : IsCompact K := (thetaSet_compact l).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hneq : ∀ u ∈ K, chartF g u ≠ chartF g x := by
      intro u hu heq
      have he' : u ∈ {y ∈ thetaSet l | chartF g y = chartF g x} := ⟨hu.1,heq⟩
      rw [exact_same_zero_fiber_flat g hx f hf hv he] at he'
      obtain ⟨t,ht,rfl⟩ := he'
      obtain ⟨hA,hB,hC⟩ := flatReplacement_params x f t
      have hd' : S ≤ ‖flatReplacement x f t-x‖ := hu.2
      rw [equal_visible_distance x _ f hA hC,hB] at hd'
      exact (not_le_of_gt hRS) (hd'.trans ((Hmax t ht).trans hR.symm.le))
    obtain ⟨e,he',He⟩ := singular_gap_from_compact g hl hg ⟨i,j,hij⟩ ⟨k,r,hkr⟩ hx hC _
      (chartF_continuous g) (fun y hy i => chartF_bound g hl.le hg hy.1 i)
      (fun y _ s t => baseV_hard g (y 0) (child y) s t) hneq
    filter_upwards [hd0,(tendsto_order.1 hd).2 η hη,(tendsto_order.1 hd).2 e he'] with n hd0' hη' he''
    apply lt_of_le_of_lt _ hSz
    apply csSup_le ⟨_,hmem (δ n) hd0'⟩
    rintro t (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact (lt_of_not_ge fun hh => (not_le_of_gt he'') ((He u ⟨hu.1,hh⟩).trans hu.2)).le
    · exact ((not_le_of_gt hη') ((Hη u hu.1).trans hu.2)).elim

#print axioms singular_positive_radius_right_limit
end
end O34
