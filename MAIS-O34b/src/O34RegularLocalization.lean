import O34RegularFiber
namespace O34
noncomputable section
open Set Metric
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩
abbrev Theta := Fin 3 → ℝ
abbrev Prof := Profile × Profile

def child (x : Theta) (i : Bool) : ℝ := if i then x 2 else x 1
def thetaSet (l : ℝ) : Set Theta := {x | ForwardFeasible l (x 0) (child x)}

theorem thetaSet_compact (l : ℝ) : IsCompact (thetaSet l) := by
  have he : thetaSet l = (Set.pi univ (fun _ : Fin 3 => Icc l (1-l))) ∩
      {x : Theta | l ≤ |x 2-x 1|} := by
    ext x
    simp only [thetaSet,mem_setOf_eq,mem_inter_iff,mem_pi,mem_univ,true_implies,child,
      if_true,if_false,ForwardFeasible,Box,mem_Icc]
    constructor
    · rintro ⟨ha,hb,hc,hd⟩
      exact ⟨fun i => by fin_cases i <;> assumption,hd⟩
    · rintro ⟨H,hd⟩
      exact ⟨H 0,H 1,H 2,hd⟩
  rw [he]
  apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
  exact isClosed_le continuous_const (((continuous_apply (2:Fin 3)).sub (continuous_apply 1)).abs)

def chartF (g : Bool → Bool → ℝ) (x : Theta) : Prof → ℝ := baseV g (x 0) (child x)
def chartR (g : Bool → Bool → ℝ) (x : Theta) (i : Prof) : ℝ :=
  reverse g (x 0) (child x) i.1 i.2

theorem chartF_continuous (g : Bool → Bool → ℝ) : Continuous (chartF g) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    change Continuous (fun x : Theta => forward g (x 0) (child x) _ _) <;>
    simp [forward,rootWeight,response,child] <;> fun_prop

theorem chartR_continuous (g : Bool → Bool → ℝ) : Continuous (chartR g) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    change Continuous (fun x : Theta => reverse g (x 0) (child x) _ _) <;>
    simp [reverse,rootWeight,response,child] <;> fun_prop

private theorem response_bound {x y b : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (p : Profile) :
    response x y b p ∈ Icc (-1:ℝ) 1 := by
  have hm := (convex_Icc (-1:ℝ) 1) hx hy (sub_nonneg.mpr hb.2) hb.1 (by ring)
  cases p
  · exact hx
  · exact hy
  · convert hm using 1 <;> simp [response] <;> ring
  · have h' := (convex_Icc (-1:ℝ) 1) hy hx (sub_nonneg.mpr hb.2) hb.1 (by ring)
    convert h' using 1 <;> simp [response] <;> ring

private theorem root_bound {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (p : Profile) :
    rootWeight a p ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := ha
  cases p <;> norm_num [rootWeight] <;> constructor <;> linarith

theorem chartF_bound (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1) {x : Theta} (hx : x ∈ thetaSet l) (i : Prof) :
    chartF g x i ∈ Icc (-1:ℝ) 1 := by
  have hx' : ForwardFeasible l (x 0) (child x) := hx
  have unit {u : ℝ} (h : Box l u) : u ∈ Icc (0:ℝ) 1 := ⟨hl.trans h.1,by linarith [h.2]⟩
  have Hw := root_bound (unit hx'.1) i.1
  exact (convex_Icc (-1:ℝ) 1)
    (response_bound (hg false false) (hg false true) (unit hx'.2.1) i.2)
    (response_bound (hg true false) (hg true true) (unit hx'.2.2.1) i.2)
    (sub_nonneg.mpr Hw.2) Hw.1 (by ring)

theorem chartR_bound (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1) {x : Theta} (hx : x ∈ thetaSet l) (i : Prof) :
    chartR g x i ∈ Icc (-1:ℝ) 1 :=
  chartF_bound (fun a b => g b a) hl (fun a b => hg b a) hx (i.2,i.1)

theorem chartR_hard (g : Bool → Bool → ℝ) (z : Theta) (x y : Bool) :
    chartR g z (hard x,hard y) = g x y := by
  cases x <;> cases y <;> simp [chartR,reverse,hard,rootWeight,response]

private theorem local_gap_from_compact (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 < l)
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

theorem regular_opposite_positive_gap (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, l ≤ g x y) (hn : ∃ x y, g x y ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l)
    (d0 : g false true-g false false ≠ 0) (d1 : g true true-g true false ≠ 0) :
    ∃ η > 0, ∀ y ∈ thetaSet l, η ≤ finitePairGauge (chartF g x) (chartR g y) := by
  apply local_gap_from_compact g hl hg hp hn hx (thetaSet_compact l) _ (chartR_continuous g)
    (fun _ hy i => chartR_bound g hl.le hg hy i) (fun _ _ => chartR_hard g _)
  intro y _ he
  apply regular_forward_no_opposite_fiber g (child x) (child y) hl hx d0 d1
  intro i j
  exact (congrFun he (i,j)).symm

theorem regular_same_outside_ball_positive_gap (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, l ≤ g x y) (hn : ∃ x y, g x y ≤ -l)
    {x : Theta} (hx : x ∈ thetaSet l)
    (d0 : g false true-g false false ≠ 0) (d1 : g true true-g true false ≠ 0)
    (he : ∃ y, g true y-g false y ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ y ∈ thetaSet l, r ≤ ‖y-x‖ → η ≤ finitePairGauge (chartF g x) (chartF g y) := by
  let K := thetaSet l ∩ {y : Theta | r ≤ ‖y-x‖}
  have hc : IsCompact K := (thetaSet_compact l).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have H := local_gap_from_compact g hl hg hp hn hx hc _ (chartF_continuous g)
    (fun y hy i => chartF_bound g hl.le hg hy.1 i)
    (fun y _ s t => baseV_hard g (y 0) (child y) s t)
  obtain ⟨η,hη,Hη⟩ := H (by
    intro y hy h
    obtain ⟨ha,hb⟩ := regular_forward_fiber_exact g (x 0) (y 0) (child x) (child y) d0 d1 he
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

#print axioms regular_opposite_positive_gap
#print axioms regular_same_outside_ball_positive_gap
end
end O34
