import O34SingularAmbiguity
import O34ProgramAttainment

namespace O34
open Set
noncomputable section
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def HasFlatCross (g : Bool → Bool → ℝ) : Prop :=
  (∃ x, rowGap g x = 0) ∧ ∃ y, colGap g y = 0

def HasThreeEqual (g : Bool → Bool → ℝ) : Prop :=
  ∃ x y, g x y = g x (!y) ∧ g x y = g (!x) y

theorem flat_cross_iff_three_equal (g : Bool → Bool → ℝ) :
    HasFlatCross g ↔ HasThreeEqual g := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨x,y,?_⟩
    cases x <;> cases y <;> simp [rowGap,colGap] at hx hy ⊢ <;>
      constructor <;> linarith
  · rintro ⟨x,y,hx,hy⟩
    refine ⟨⟨x,?_⟩,⟨y,?_⟩⟩
    · cases y <;> simp [rowGap] at hx ⊢ <;> linarith
    · cases x <;> simp [colGap] at hy ⊢ <;> linarith

theorem exact_opposite_zero_iff_profiles (g : Bool → Bool → ℝ) {l : ℝ} {q : PairParams}
    (hl : 0 < l) (hq : Feasible l q) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0) :
    regretD g q = 0 ↔ ∀ i j, forward g q.a q.u i j = reverse g q.b q.v i j := by
  let x : Theta := ![q.a,q.u false,q.u true]
  let y : Theta := ![q.b,q.v false,q.v true]
  have hu (b : Bool) : child x b = q.u b := by cases b <;> rfl
  have hv (b : Bool) : child y b = q.v b := by cases b <;> rfl
  have hF : x ∈ thetaSet l := by
    exact ⟨hq.1,hq.2.2.1 false,hq.2.2.1 true,hq.2.2.2.2.1⟩
  have hR : y ∈ thetaSet l := by
    exact ⟨hq.2.1,hq.2.2.2.1 false,hq.2.2.2.1 true,hq.2.2.2.2.2⟩
  obtain ⟨i,j,hp⟩ := hp
  obtain ⟨i',j',hn⟩ := hn
  let m := min (g i j) (-g i' j')
  have hm : 0 < m := lt_min hp (neg_pos.mpr hn)
  let v : Prof → ℝ := fun k => forward g q.a q.u k.1 k.2
  let w : Prof → ℝ := fun k => reverse g q.b q.v k.1 k.2
  have ha : ∃ k, v k = w k ∧ m ≤ v k := by
    refine ⟨(hard i,hard j),?_⟩
    cases i <;> cases j <;> simpa [v,w,hard,forward,reverse,rootWeight,response] using
      (show m ≤ g _ _ from min_le_left _ _)
  have hb : ∃ k, v k = w k ∧ v k ≤ -m := by
    refine ⟨(hard i',hard j'),?_⟩
    have h : g i' j' ≤ -m := by have := min_le_right (g i j) (-g i' j'); linarith
    cases i' <;> cases j' <;> simpa [v,w,hard,forward,reverse,rootWeight,response] using h
  have H (k : Prof) : v k ∈ Icc (-1:ℝ) 1 ∧ w k ∈ Icc (-1:ℝ) 1 := by
    constructor
    · simpa only [v,chartF,baseV,show x 0 = q.a from rfl,funext hu] using chartF_bound g hl.le hg hF k
    · simpa only [w,chartR,show y 0 = q.b from rfl,funext hv] using chartR_bound g hl.le hg hR k
  change finitePairGauge v w = 0 ↔ _
  rw [exact_gauge_zero_iff v w hm ha hb H]
  exact ⟨fun h i j => congrFun h (i,j),fun h => funext fun (i,j) => h i j⟩

theorem flat_cross_forces_corner_zero (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0)
    (f c : Bool) (hf : rowGap g f = 0) (hc : colGap g c = 0) :
    let q : PairParams := ⟨l,l,fun i => if i = f then 2*l else l,fun i => if i = c then 2*l else l⟩
    Feasible l q ∧ regretD g q = 0 := by
  dsimp only
  have hlow : Box l l := ⟨le_rfl,by linarith⟩
  have hhigh : Box l (2*l) := ⟨by linarith,by linarith⟩
  have hbox (f i : Bool) : Box l (if i=f then 2*l else l) := by split <;> assumption
  have hedge (f : Bool) :
      l ≤ |(if true=f then 2*l else l)-(if false=f then 2*l else l)| := by
    cases f <;> simp <;> first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)]
    all_goals linarith
  have H : Feasible l (⟨l,l,fun i => if i = f then 2*l else l,fun i => if i = c then 2*l else l⟩ : PairParams) :=
    ⟨hlow,hlow,hbox f,hbox c,hedge f,hedge c⟩
  refine ⟨H,(exact_opposite_zero_iff_profiles g hl H hg hp hn).2 ?_⟩
  apply exact_cross_fiber_sufficient
  · intro i
    by_cases hi : i = f
    · subst i; simp [hf]
    · simp [hi]
  · intro i
    by_cases hi : i = c
    · subst i; simp [hc]
    · simp [hi]

/-- Theorem 10.1: the attained original full-class graph threshold vanishes
exactly on the flat row/column (equivalently three equal entries) locus. -/
theorem exact_graph_zero_locus (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0) :
    (∃ q, Feasible l q ∧ regretD g q = 0) ↔ HasThreeEqual g := by
  rw [← flat_cross_iff_three_equal]
  constructor
  · rintro ⟨q,hq,h0⟩
    have H := (exact_opposite_zero_iff_profiles g hl hq hg hp hn).1 h0
    constructor
    · by_contra! h
      exact regular_forward_no_opposite_fiber g q.u q.v hl
        ⟨hq.1,hq.2.2.1 false,hq.2.2.1 true,hq.2.2.2.2.1⟩ (h false) (h true) H
    · by_contra! h
      have e0 := reverse_fiber_visible_col g q.a q.b q.u q.v H false (h false)
      have e1 := reverse_fiber_visible_col g q.a q.b q.u q.v H true (h true)
      have hedge := hq.2.2.2.2.2
      rw [e0,e1,sub_self,abs_zero] at hedge
      exact hl.not_ge hedge
  · rintro ⟨⟨f,hf⟩,⟨c,hc⟩⟩
    obtain ⟨hfq,hD⟩ := flat_cross_forces_corner_zero g hl h3 hg hp hn f c hf hc
    exact ⟨_,hfq,hD⟩

theorem opposite_regret_nonneg (g : Bool → Bool → ℝ) (q : PairParams) : 0 ≤ regretD g q := by
  let C := convexHull ℝ (profilePairs g q)
  have hc : IsCompact C := (Set.finite_range _).isCompact_convexHull
  have hz : point g q .hard0 .hard0 ∈ C := subset_convexHull ℝ _ ⟨(.hard0,.hard0),rfl⟩
  have h0 : overlap (point g q .hard0 .hard0) = 0 := by
    simp [point,forward,reverse,response,rootWeight,overlap,mul_self_nonneg]
  apply le_csSup (hc.image overlap_continuous).bddAbove
  exact ⟨_,hz,h0⟩

theorem attained_graph_minimum_zero_locus (g : Bool → Bool → ℝ) {l t : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0)
    {q : PairParams} (hq : Feasible l q) (ht : regretD g q = t)
    (hmin : ∀ p, Feasible l p → t ≤ regretD g p) :
    t = 0 ↔ HasThreeEqual g := by
  rw [← exact_graph_zero_locus g hl h3 hg hp hn]
  exact ⟨fun h => ⟨q,hq,ht.trans h⟩,by
    rintro ⟨p,hp',h⟩
    exact le_antisymm ((hmin p hp').trans_eq h) (ht ▸ opposite_regret_nonneg g q)⟩

/-- Uniform worst utility witness with the paper's M1, M3 and M6 margins. -/
theorem original_uniform_zero_witness {l : ℝ} (hl : 0 < l) (h3 : l ≤ 1/3) :
    let g : Bool → Bool → ℝ := fun x y => if x && y then l else -l
    (∀ x y, g x y ∈ Icc (-1:ℝ) 1) ∧ (∃ x y, l ≤ g x y) ∧ (∃ x y, g x y ≤ -l) ∧
    l ≤ max |rowGap g false| |rowGap g true| ∧
    l ≤ max |colGap g false| |colGap g true| ∧ ∃ q, Feasible l q ∧ regretD g q = 0 := by
  let g : Bool → Bool → ℝ := fun x y => if x && y then l else -l
  have H (x y : Bool) : g x y ∈ Icc (-1:ℝ) 1 := by
    cases x <;> cases y <;> change _ ≤ _ ∧ _ ≤ _ <;> simp [g] <;> constructor <;> linarith
  have hp : ∃ x y, l ≤ g x y := ⟨true,true,le_rfl⟩
  have hn : ∃ x y, g x y ≤ -l := ⟨false,false,le_rfl⟩
  have hb : l ≤ |l- -l| := by have := le_abs_self (l- -l); linarith
  refine ⟨H,hp,hn,?_,?_,?_⟩
  · exact hb.trans (le_max_right _ _)
  · exact hb.trans (le_max_right _ _)
  · exact (exact_graph_zero_locus g hl h3 H ⟨true,true,hl⟩ ⟨false,false,neg_lt_zero.mpr hl⟩).2
      ⟨false,false,rfl,rfl⟩

#print axioms flat_cross_iff_three_equal
#print axioms exact_opposite_zero_iff_profiles
#print axioms flat_cross_forces_corner_zero
#print axioms exact_graph_zero_locus
#print axioms attained_graph_minimum_zero_locus
#print axioms original_uniform_zero_witness
end
end O34
