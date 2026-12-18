import O34GraphTwoSided

namespace O34
open Set
noncomputable section
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def gapUtility (u : Bool → Bool → Bool → ℝ) : Bool → Bool → ℝ :=
  fun x y => u true x y-u false x y

def admissibleUtility (l : ℝ) (u : Bool → Bool → Bool → ℝ) : Prop :=
  (∀ d x y, u d x y ∈ Icc (0:ℝ) 1) ∧
  (∀ x y, l≤|gapUtility u x y|) ∧
  (∃ x y, 0<gapUtility u x y) ∧ (∃ x y, gapUtility u x y<0) ∧
  l≤max |rowGap (gapUtility u) false| |rowGap (gapUtility u) true| ∧
  l≤max |colGap (gapUtility u) false| |colGap (gapUtility u) true|

theorem any_graph_feasible_margin_le_third {l : ℝ} {x : Theta} (hx : x ∈ thetaSet l) :
    l≤1/3 := by
  rcases hx with ⟨_,h0,h1,hgap⟩
  have hh : |child x true-child x false|≤1-2*l := by
    apply abs_le.mpr
    exact ⟨by linarith [h0.2,h1.1],by linarith [h0.1,h1.2]⟩
  linarith [hgap.trans hh]

/-- Proposition 3.2. Both directions use the paper's actual parameter box and
utility; the notation treats lambda > 0 as part of the published domain. -/
theorem original_admissible_margin_range (l : ℝ) :
    (0<l ∧ ∃ u, admissibleUtility l u ∧ (thetaSet l).Nonempty) ↔ 0<l ∧ l≤1/3 := by
  constructor
  · rintro ⟨hl,u,_,x,hx⟩
    exact ⟨hl,any_graph_feasible_margin_le_third hx⟩
  · rintro ⟨hl,h3⟩
    let u : Bool → Bool → Bool → ℝ := fun d x y =>
      if d then (1/2:ℝ)+(if x && y then l else -l) else 1/2
    have hGap (x y) : gapUtility u x y=(if x && y then l else -l) := by
      simp only [gapUtility,u,if_true,if_false,Bool.false_eq_true]
      ring
    have hu : admissibleUtility l u := by
      refine ⟨?_,?_,⟨true,true,?_⟩,⟨false,false,?_⟩,?_,?_⟩
      · intro d x y
        cases d <;> cases x <;> cases y <;> norm_num [u] <;> (try constructor) <;> linarith
      · intro x y
        rw [hGap]
        split <;> simp [abs_of_pos hl]
      · simpa only [hGap] using hl
      · simpa only [hGap] using neg_lt_zero.mpr hl
      · have H : l≤|l- -l| := by have := le_abs_self (l- -l); linarith
        exact (by simpa only [rowGap,hGap] using H :
          l≤|rowGap (gapUtility u) true|).trans (le_max_right _ _)
      · have H : l≤|l- -l| := by have := le_abs_self (l- -l); linarith
        exact (by simpa only [colGap,hGap] using H :
          l≤|colGap (gapUtility u) true|).trans (le_max_right _ _)
    let x : Theta := ![2*l,l,2*l]
    have hA : Box l (2*l) := ⟨by linarith,by linarith⟩
    have hB : Box l l := ⟨le_rfl,by linarith⟩
    have hedge : l≤|2*l-l| := by rw [show 2*l-l=l by ring,abs_of_pos hl]
    exact ⟨hl,u,hu,x,hA,hB,hA,hedge⟩

theorem original_all_utilities_empty_above_third {l : ℝ} (hl : 1/3<l) :
    thetaSet l = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hl.not_ge (any_graph_feasible_margin_le_third h))

def graphChart (g : Bool → Bool → ℝ) (rev : Bool) (x : Theta) : Prof → ℝ :=
  if rev then chartR g x else chartF g x

private theorem graph_chart_hard (g : Bool → Bool → ℝ) (rev : Bool) (x : Theta) (i j : Bool) :
    graphChart g rev x (hard i,hard j) = g i j := by
  cases rev
  · change baseV g (x 0) (child x) (hard i,hard j) = _
    cases i <;> cases j <;> simp [baseV,hard,forward,rootWeight,response]
  · exact chartR_hard g x i j

private theorem generic_gauge_upper {I : Type*} [Fintype I] [Nonempty I] (v w : I → ℝ) :
    finitePairGauge v w≤‖v-w‖/4 := by
  let C := convexHull ℝ (range fun i => (v i,w i))
  let S := {z : ℝ×ℝ | |z.1-z.2|≤‖v-w‖}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |a*x.1+b*y.1-(a*x.2+b*y.2)|≤‖v-w‖
    rw [show a*x.1+b*y.1-(a*x.2+b*y.2)=a*(x.1-x.2)+b*(y.1-y.2) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    change |x.1-x.2|≤‖v-w‖ at hx
    change |y.1-y.2|≤‖v-w‖ at hy
    have hu := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    rwa [← add_mul,hab,one_mul] at hu
  have hun : C⊆S := convexHull_min (by
    rintro _ ⟨i,rfl⟩
    simpa [Real.norm_eq_abs,S] using norm_le_pi_norm (v-w) i) hS
  obtain ⟨z,hz,hE⟩ := finite_pair_gauge_attains v w
  rw [← hE]
  exact (overlap_quarter_difference z.1 z.2).trans (div_le_div_of_nonneg_right (hun hz) (by norm_num))

/-- Proposition 6.3 including same and wrong orientations, same utility, exact
published margins and both original sup-norm constants. -/
theorem original_supnorm_comparison (g : Bool → Bool → ℝ) {l : ℝ} {x y : Theta}
    (hl : 0<l) (hx : x ∈ thetaSet l) (hy : y ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l≤g i j) (hn : ∃ i j, g i j≤ -l) (rx ry : Bool) :
    let v := graphChart g rx x
    let w := graphChart g ry y
    l/(4*(1+l))*‖v-w‖ ≤ finitePairGauge v w ∧
    finitePairGauge v w ≤ ‖v-w‖/4 ∧ (finitePairGauge v w=0 ↔ v=w) := by
  let v := graphChart g rx x
  let w := graphChart g ry y
  let k := l/(4*(1+l))
  have hk : 0<k := by dsimp [k]; positivity
  obtain ⟨i,j,hi⟩ := hp
  obtain ⟨r,s,hs⟩ := hn
  have hwp : ∃ i, v i=w i ∧ l≤v i := by
    refine ⟨(hard i,hard j),?_⟩
    simp only [v,w,graph_chart_hard,true_and]
    exact hi
  have hwn : ∃ i, v i=w i ∧ v i≤ -l := by
    refine ⟨(hard r,hard s),?_⟩
    simp only [v,w,graph_chart_hard,true_and]
    exact hs
  have H (i : Prof) : v i ∈ Icc (-1:ℝ) 1 ∧ w i ∈ Icc (-1:ℝ) 1 := by
    constructor
    · cases rx
      · exact chartF_bound g hl.le hg hx i
      · exact chartR_bound g hl.le hg hx i
    · cases ry
      · exact chartF_bound g hl.le hg hy i
      · exact chartR_bound g hl.le hg hy i
  have hpnt (i : Prof) := exact_gauge_anchored_contrast v w hl hwp hwn H i
  have hg0 : 0≤finitePairGauge v w := (mul_nonneg hk.le (abs_nonneg _)).trans (hpnt (.hard0,.hard0))
  have G : ‖v-w‖≤finitePairGauge v w/k := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hg0 hk.le)).2
    intro i
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀ hk).2 (by rw [mul_comm]; exact hpnt i)
  exact ⟨(mul_comm k ‖v-w‖) ▸ (le_div_iff₀ hk).1 G,generic_gauge_upper v w,
    exact_gauge_zero_iff v w hl hwp hwn H⟩

#print axioms original_admissible_margin_range
#print axioms original_all_utilities_empty_above_third
#print axioms original_supnorm_comparison
end
end O34
