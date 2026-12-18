import O34ReverseMirror
namespace O34
noncomputable section
open Set
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

private theorem response_eq_if_contrast {g0 g1 a b : ℝ}
    (h : (a-b)*(g1-g0) = 0) (i : Profile) :
    response g0 g1 a i = response g0 g1 b i := by
  cases i <;> unfold response <;> nlinarith only [h]

theorem exact_cross_fiber_sufficient (g : Bool → Bool → ℝ)
    (a r : ℝ) (b u : Bool → ℝ)
    (hb : ∀ i, (b i-r)*rowGap g i = 0)
    (hu : ∀ j, (u j-a)*colGap g j = 0) :
    ∀ i j, forward g a b i j = reverse g r u i j := by
  intro i j
  let p : PairParams := ⟨a,r,b,u⟩
  have he := product_profile_eq g p i j
  change forward g a (fun _ => r) i j = reverse g r (fun _ => a) i j at he
  calc
    _ = forward g a (fun _ => r) i j := by
      unfold forward
      rw [response_eq_if_contrast (hb false),response_eq_if_contrast (hb true)]
    _ = reverse g r (fun _ => a) i j := he
    _ = _ := by
      unfold reverse
      rw [← response_eq_if_contrast (hu false),← response_eq_if_contrast (hu true)]

theorem exact_opposite_witness_flat (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hx : x ∈ thetaSet l) (f c : Bool)
    (hf : rowGap g f = 0) (hc : colGap g c = 0)
    (hK : (Companion l (x 0)).Nonempty) :
    ∃ y ∈ thetaSet l, chartR g y = chartF g x := by
  obtain ⟨s,hs⟩ := hK
  let b := child x
  let a := x 0
  let r := b (!f)
  let u : Bool → ℝ := fun j => if j = c then s else a
  let y : Theta := ![r,u false,u true]
  have ha : Box l a := hx.1
  have hR : Box l r := by cases f; exact hx.2.2.1; exact hx.2.1
  have hU (j : Bool) : Box l (u j) := by unfold u; split; exact hs.1; exact ha
  have huedge : l ≤ |u true-u false| := by
    cases c
    · simpa [u,abs_sub_comm] using hs.2
    · exact hs.2
  have hfY : y ∈ thetaSet l := ⟨hR,hU false,hU true,huedge⟩
  refine ⟨y,hfY,?_⟩
  funext ij
  change reverse g r u ij.1 ij.2 = forward g a b ij.1 ij.2
  symm
  apply exact_cross_fiber_sufficient
  · intro i
    cases i <;> cases f <;> simp_all [r]
  · intro j
    by_cases h : j = c
    · subst j
      simp [hc]
    · simp [u,h]

private theorem full_radius_errors_bounded_one (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 ≤ l) (hx : x ∈ thetaSet l) (δ : ℝ) :
    ∀ w ∈ radiusErrors g l x δ, w ≤ 1 := by
  have HB (z : Theta) (hz : z ∈ thetaSet l) (k : Fin 3) : Box l (z k) := by
    change ForwardFeasible l (z 0) (child z) at hz
    fin_cases k
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
  rintro w (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    intro i
    rw [Real.norm_eq_abs,abs_le]
    have h₁ := HB x hx i
    have h₂ := HB y hy.1 i
    change -1 ≤ y i-x i ∧ y i-x i ≤ 1
    exact ⟨by linarith [h₁.2,h₂.1],by linarith [h₂.2,h₁.1]⟩
  · exact le_rfl

/-- Original Theorem 9.1(A), including the δ=0 endpoint. -/
theorem singular_ambiguity_radius_one (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (f c : Bool) (hf : rowGap g f = 0) (hc : colGap g c = 0)
    (hK : (Companion l (x 0)).Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    chartRadius g l x δ = 1 := by
  obtain ⟨y,hy,he⟩ := exact_opposite_witness_flat g hx f c hf hc hK
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  have hp' : ∃ i, chartF g x i = chartR g y i ∧ l ≤ chartF g x i :=
    ⟨(hard i,hard j),congrFun he.symm _,by simpa [chartF] using hij⟩
  have hn' : ∃ i, chartF g x i = chartR g y i ∧ chartF g x i ≤ -l :=
    ⟨(hard k,hard r),congrFun he.symm _,by simpa [chartF] using hkr⟩
  have H := (exact_gauge_zero_iff (chartF g x) (chartR g y) hl hp' hn'
    (fun i => ⟨chartF_bound g hl.le hg hx i,chartR_bound g hl.le hg hy i⟩)).2 he.symm
  have hm : (1:ℝ) ∈ radiusErrors g l x δ := Or.inr ⟨y,⟨hy,H.le.trans hδ⟩,rfl⟩
  have hbound := full_radius_errors_bounded_one g hl.le hx δ
  exact le_antisymm (csSup_le ⟨1,hm⟩ hbound) (le_csSup ⟨1,hbound⟩ hm)

#print axioms exact_opposite_witness_flat
#print axioms singular_ambiguity_radius_one
end
end O34
