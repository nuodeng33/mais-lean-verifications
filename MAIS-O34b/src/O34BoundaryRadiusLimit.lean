import O34BoundaryCoercivity
import Mathlib.Analysis.Normed.MulAction
namespace O34
noncomputable section
open Set Filter Metric
open scoped Topology
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

private theorem boundary_gap_from_compact (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 < l)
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

theorem boundary_opposite_positive_gap (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, l ≤ g x y) (hn : ∃ x y, g x y ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l)
    (hy : ∃ y, colGap g y ≠ 0)
    (hno : (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l (x 0) = ∅) :
    ∃ η > 0, ∀ y ∈ thetaSet l, η ≤ finitePairGauge (chartF g x) (chartR g y) := by
  apply boundary_gap_from_compact g hl hg hp hn hx (thetaSet_compact l) _ (chartR_continuous g)
    (fun _ hy i => chartR_bound g hl.le hg hy i) (fun _ _ => chartR_hard g _)
  intro y hy' he
  apply boundary_no_opposite_fiber g (child x) (child y) hl hy' hy hno
  intro i j
  exact (congrFun he (i,j)).symm

theorem boundary_same_outside_ball_positive_gap (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, l ≤ g x y) (hn : ∃ x y, g x y ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l)
    (f : Bool) (hv : rowGap g (!f) ≠ 0) (he : ∃ y, colGap g y ≠ 0)
    (hK : Companion l (child x (!f)) = {child x f})
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ y ∈ thetaSet l, r ≤ ‖y-x‖ → η ≤ finitePairGauge (chartF g x) (chartF g y) := by
  let K := thetaSet l ∩ {y : Theta | r ≤ ‖y-x‖}
  have hc : IsCompact K := (thetaSet_compact l).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have H := boundary_gap_from_compact g hl hg hp hn hx hc _ (chartF_continuous g)
    (fun y hy i => chartF_bound g hl.le hg hy.1 i)
    (fun y _ s t => baseV_hard g (y 0) (child y) s t)
  obtain ⟨η,hη,Hη⟩ := H (by
    intro y hy h
    obtain ⟨ha,hb⟩ := boundary_forward_fiber_exact g (child x) (child y) f hy.1 hv he hK
      (fun i j => (congrFun h (i,j)).symm)
    have hh0 := congrFun hb false
    have hh1 := congrFun hb true
    have hyx : y = x := by
      funext i
      fin_cases i
      · exact ha
      · exact hh0
      · exact hh1
    have hh := hy.2
    change r ≤ ‖y-x‖ at hh
    rw [hyx,sub_self,norm_zero] at hh
    exact (not_lt_of_ge hh) hr)
  exact ⟨η,hη,fun y hy hy' => Hη y ⟨hy,hy'⟩⟩

private theorem boundary_radius_bounded (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) :
    BddAbove (radiusErrors g l x δ) := by
  obtain ⟨B,hB⟩ := ((thetaSet_compact l).image
    ((continuous_id.sub continuous_const).norm : Continuous (fun y : Theta => ‖y-x‖))).bddAbove
  refine ⟨max B 1,?_⟩
  rintro u (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
  · exact (hB ⟨y,hy.1,rfl⟩).trans (le_max_left _ _)
  · exact le_max_right _ _

private theorem boundaryStepTheta (x h : Theta) (d : ℝ) :
    child (x+d • h) = stepChild (child x) d h := by
  funext p
  cases p <;> rfl

theorem boundary_full_radius_limit (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (f : Bool) (hf : rowGap g f = 0) (hv : rowGap g (!f) ≠ 0)
    (he : ∃ j, colGap g j ≠ 0) (hK : Companion l (child x (!f)) = {child x f})
    (hno : (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l (x 0) = ∅) :
    ∃ (u : Theta), forwardTangent l (x 0) (child x) u ∧ ‖u‖ = 1 ∧
      0 < chartSlope g (x 0) (child x) u ∧
      (∀ h, forwardTangent l (x 0) (child x) h → ‖h‖ = 1 →
        chartSlope g (x 0) (child x) u ≤ chartSlope g (x 0) (child x) h) ∧
      ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < δ n) →
        Tendsto (fun n => chartRadius g l x (δ n)/δ n) atTop
          (𝓝 (1/chartSlope g (x 0) (child x) u)) := by
  have hps : ∃ i j, 0 < g i j := by obtain ⟨i,j,H⟩ := hp; exact ⟨i,j,hl.trans_le H⟩
  have hns : ∃ i j, g i j < 0 := by obtain ⟨i,j,H⟩ := hn; exact ⟨i,j,by linarith⟩
  obtain ⟨i,j,hpij⟩ := hps
  obtain ⟨k,r,hnkr⟩ := hns
  have hpv : ∃ i, 0 < baseV g (x 0) (child x) i := ⟨(hard i,hard j),by simpa using hpij⟩
  have hnv : ∃ i, baseV g (x 0) (child x) i < 0 := ⟨(hard k,hard r),by simpa using hnkr⟩
  obtain ⟨u,hu,hnorm,hc,hmin⟩ := boundary_forward_min_unit_slope g l (x 0) (child x)
    hx h3 ⟨i,j,hpij⟩ ⟨k,r,hnkr⟩ f hl hv hK he
  let c := chartSlope g (x 0) (child x) u
  have hc' : 0 < c := hc
  refine ⟨u,hu,hnorm,hc,hmin,?_⟩
  intro δ hδ hδ0
  have hB : ∀ n, BddAbove (radiusErrors g l x (δ n)) := fun n => boundary_radius_bounded g l x (δ n)
  have lower (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, 1/(c+η) ≤ chartRadius g l x (δ n)/δ n := by
    have H := radius_lower_ray_sequence g hx hu hpv hnv δ hδ hδ0 η hη hc'.le
    filter_upwards [H,hδ0] with n H hn
    let d := δ n/(c+η)
    have hd : 0 < d := div_pos hn (add_pos hc' hη)
    have hy : x+d • u ∈ thetaSet l := by
      change ForwardFeasible l ((x+d • u) 0) (child (x+d • u))
      rw [boundaryStepTheta]
      exact H.1
    have hval : finitePairGauge (chartF g x) (chartF g (x+d • u)) ≤ δ n := by
      unfold chartF
      rw [boundaryStepTheta]
      exact H.2
    have hdist : ‖x+d • u-x‖ = d := by
      rw [show x+d • u-x = d • u by abel,norm_smul,hnorm,mul_one,Real.norm_eq_abs,abs_of_pos hd]
    have hm : d ∈ radiusErrors g l x (δ n) :=
      Or.inl ⟨x+d • u,⟨hy,hval⟩,hdist⟩
    exact (le_div_iff₀ hn).2 (by
      calc
        (1/(c+η))*δ n = d := by dsimp [d]; ring
        _ ≤ _ := le_csSup (hB n) hm)
  have upper (s : ℝ) (hs0 : 0 < s) (hsc : s < c) :
      ∀ᶠ n in atTop, chartRadius g l x (δ n)/δ n ≤ 1/s := by
    obtain ⟨e,he0,He⟩ := uniform_realized_chart_lower g (child x) hl hpv hnv hsc hmin
    obtain ⟨ηs,hηs,Hs⟩ := boundary_same_outside_ball_positive_gap g hl hg hp hn hx f hv he hK he0
    obtain ⟨ηo,hηo,Ho⟩ := boundary_opposite_positive_gap g hl hg hp hn hx he hno
    have hsD := (tendsto_order.1 hδ).2 ηs hηs
    have hoD := (tendsto_order.1 hδ).2 ηo hηo
    filter_upwards [hδ0,hsD,hoD,lower 1 zero_lt_one] with n hδn hsn hon hlower
    have hnempty : (radiusErrors g l x (δ n)).Nonempty := by
      have hl' : 0 < chartRadius g l x (δ n)/δ n :=
        (div_pos one_pos (by linarith)).trans_le hlower
      by_contra! hm
      have hzero : radiusErrors g l x (δ n) = ∅ := hm
      simp [chartRadius,hzero] at hl'
    apply (div_le_iff₀ hδn).2
    suffices HH : chartRadius g l x (δ n) ≤ δ n/s by
      calc
        _ ≤ _ := HH
        _ = _ := by ring
    apply csSup_le hnempty
    rintro w (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · let d := ‖y-x‖
      have hsmall : d < e := lt_of_not_ge (fun H => (not_le_of_gt hsn) ((Hs y hy.1 H).trans hy.2))
      by_cases hd0 : d = 0
      · change d ≤ _
        rw [hd0]
        positivity
      · have hdpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        let h : Theta := d⁻¹ • (y-x)
        have hdH : d • h = y-x := by
          rw [show d • h = (d*d⁻¹) • (y-x) by simp [h,smul_smul],mul_inv_cancel₀ hd0,one_smul]
        have hxy : x+d • h = y := by rw [hdH]; abel
        have hnorm : ‖h‖ = 1 := by
          rw [show ‖h‖ = ‖d⁻¹‖*d by exact norm_smul _ _,Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hdpos),inv_mul_cancel₀ hd0]
        have hfeas : ForwardFeasible l (x 0+d*h 0) (stepChild (child x) d h) := by
          have hh : x+d • h ∈ thetaSet l := hxy.symm ▸ hy.1
          change ForwardFeasible l ((x+d • h) 0) (child (x+d • h)) at hh
          rw [boundaryStepTheta] at hh
          exact hh
        have hG : stepGauge g (x 0) (child x) d h =
            finitePairGauge (chartF g x) (chartF g y) := by
          rw [← hxy]
          simp only [chartF,stepGauge,boundaryStepTheta,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        change d ≤ _
        exact (le_div_iff₀ hs0).2 (by
          rw [mul_comm]
          exact (He d h hdpos hsmall hnorm hfeas).trans (hG.le.trans hy.2))
    · exact ((not_le_of_gt hon) ((Ho y hy.1).trans hy.2)).elim
  apply tendsto_order.2
  constructor
  · intro k hk
    by_cases hk0 : 0 < k
    · have hkc : k*c < 1 := (lt_div_iff₀ hc').mp hk
      let η := (1/k-c)/2
      have hη : 0 < η := by
        have hh := (lt_div_iff₀ hk0).2 (by simpa [mul_comm] using hkc : c*k < 1)
        dsimp [η]; linarith
      have hlt : k < 1/(c+η) := by
        apply (lt_div_iff₀ (add_pos hc' hη)).2
        have hE : η*k = (1-c*k)/2 := by dsimp [η]; field_simp [hk0.ne'] <;> ring
        nlinarith only [hE,hkc]
      exact (lower η hη).mono fun _ h => hlt.trans_le h
    · exact (lower 1 zero_lt_one).mono fun _ h =>
        (lt_of_le_of_lt (le_of_not_gt hk0) (div_pos one_pos (by linarith))).trans_le h
  · intro k hk
    have hk0 : 0 < k := (div_pos one_pos hc').trans hk
    have hkc : 1 < k*c := (div_lt_iff₀ hc').mp hk
    let s := (c+1/k)/2
    have hsc : s < c := by
      have H := (div_lt_iff₀ hk0).2 (by simpa [mul_comm] using hkc : 1 < c*k)
      dsimp [s]; linarith
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hlt : 1/s < k := by
      apply (div_lt_iff₀ hs0).2
      have hh : k*s = (k*c+1)/2 := by dsimp [s]; field_simp [hk0.ne'] <;> ring
      linarith
    exact (upper s hs0 hsc).mono fun _ h => h.trans_lt hlt

#print axioms boundary_full_radius_limit
end
end O34
