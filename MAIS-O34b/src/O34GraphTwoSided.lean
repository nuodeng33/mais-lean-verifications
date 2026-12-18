import O34GraphBoundConstants

namespace O34
open Set
noncomputable section
local instance : Nonempty Prof := ⟨(.hard0,.hard0)⟩
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

private theorem unit_weight {l a : ℝ} (hl : 0 ≤ l) (ha : Box l a) (i : Profile) :
    rootWeight a i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := ha
  cases i <;> simp [rootWeight] <;> constructor <;> linarith

private theorem mix_abs_bound {M p x y : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) : |(1-p)*x+p*y| ≤ M := by
  have h := abs_add_le ((1-p)*x) (p*y)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg hp.1] at h
  apply h.trans
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp.2)
  have h₂ := mul_le_mul_of_nonneg_left hy hp.1
  linarith

private theorem response_abs {M x y a : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Profile) : |response x y a i| ≤ M := by
  cases i
  · exact hx
  · exact hy
  · convert mix_abs_bound ha hx hy using 2; simp [response]; ring
  · convert mix_abs_bound ha hy hx using 2; simp [response]; ring

private theorem forward_abs {G l a : ℝ} {b : Bool → ℝ} {g : Bool → Bool → ℝ}
    (hl : 0 ≤ l) (ha : Box l a) (hb : ∀ x, Box l (b x)) (hg : ∀ x y, |g x y| ≤ G)
    (i j : Profile) : |forward g a b i j| ≤ G := by
  apply mix_abs_bound (unit_weight hl ha i)
  · exact response_abs (hg false false) (hg false true) ⟨hl.trans (hb false).1,by linarith [(hb false).2]⟩ j
  · exact response_abs (hg true false) (hg true true) ⟨hl.trans (hb true).1,by linarith [(hb true).2]⟩ j

private theorem product_dev_forward {l M : ℝ} (hl : 0 ≤ l) (g : Bool → Bool → ℝ)
    (q : PairParams) (ha : Box l q.a) (h : ∀ x, |rowGap g x*(q.u x-q.b)| ≤ M)
    (i j : Profile) :
    |forward g q.a q.u i j - forward g q.a (fun _ => q.b) i j| ≤ M := by
  have h_' (x : Bool) : |response (g x false) (g x true) (q.u x) j -
      response (g x false) (g x true) q.b j| ≤ M := by
    cases j
    · simp [response]; exact (abs_nonneg _).trans (h x)
    · simp [response]; exact (abs_nonneg _).trans (h x)
    · convert h x using 2; simp [response,rowGap]; ring
    · rw [show response (g x false) (g x true) (q.u x) .flip -
          response (g x false) (g x true) q.b .flip = -(rowGap g x*(q.u x-q.b)) by
        simp [response,rowGap]; ring,abs_neg]
      exact h x
  convert mix_abs_bound (unit_weight hl ha i) (h_' false) (h_' true) using 2
  unfold forward
  ring

private theorem pair_gap_compact_upper (g : Bool → Bool → ℝ) (q : PairParams) {M : ℝ}
    (H : ∀ i j, |forward g q.a q.u i j - reverse g q.b q.v i j| ≤ M) :
    regretD g q ≤ M/4 := by
  let C := convexHull ℝ (profilePairs g q)
  let S := {z : ℝ × ℝ | |z.1-z.2| ≤ M}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
    have h := mix_abs_bound hb' hx hy
    have he : 1-b=a := by linarith
    rw [he] at h
    change |a*x.1+b*y.1-(a*x.2+b*y.2)| ≤ M
    convert h using 2; ring
  have hsub : C ⊆ S := convexHull_min (by rintro _ ⟨⟨i,j⟩,rfl⟩; exact H i j) hconv
  obtain ⟨z,hz,he⟩ := finite_pair_gauge_attains
    (fun k : Prof => forward g q.a q.u k.1 k.2) (fun k : Prof => reverse g q.b q.v k.1 k.2)
  change overlap z = regretD g q at he
  rw [← he]
  exact (overlap_quarter_difference _ _).trans (div_le_div_of_nonneg_right (hsub hz) (by norm_num))

theorem exact_graph_upper_witness (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) :
    ∃ q, Feasible l q ∧ regretD g q ≤ (mrow g l+mcol g l)/4 := by
  obtain ⟨b,hb,hb0,hb1⟩ := edge_weighted_center_witness hl h3 (rowGap g false) (rowGap g true)
  obtain ⟨a,ha,ha0,ha1⟩ := edge_weighted_center_witness hl h3 (colGap g false) (colGap g true)
  let t := fun k : Bool => if k then 2*l else l
  let q : PairParams := ⟨a,b,t,t⟩
  have ht (i : Bool) : Box l (t i) := by
    cases i <;> simp only [t, Bool.false_eq_true, if_false, if_true,Box] <;>
      constructor <;> linarith
  have hedge : l ≤ |t true-t false| := by
    change l ≤ |2*l-l|
    rw [show 2*l-l=l by ring, abs_of_nonneg hl.le]
  have hq : Feasible l q := ⟨ha,hb,ht,ht,hedge,hedge⟩
  refine ⟨q,hq,pair_gap_compact_upper g q ?_⟩
  intro i j
  have hF := product_dev_forward hl.le g q ha (fun x => by cases x <;> assumption) i j
  let qt : PairParams := ⟨q.b,q.a,q.v,q.u⟩
  have hR : |reverse g q.b q.v i j - reverse g q.b (fun _ => q.a) i j| ≤ mcol g l :=
    product_dev_forward hl.le (fun x y => g y x) qt hb (fun x => by cases x <;> assumption) j i
  have he := product_profile_eq g q i j
  change forward g q.a (fun _ => q.b) i j = reverse g q.b (fun _ => q.a) i j at he
  have hsplit : forward g q.a q.u i j - reverse g q.b q.v i j =
      (forward g q.a q.u i j-forward g q.a (fun _ => q.b) i j) -
        (reverse g q.b q.v i j-reverse g q.b (fun _ => q.a) i j) := by linarith
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add hF hR)

def maximumCell (g : Bool → Bool → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Bool × Bool)).Nonempty)
    (fun i => g i.1 i.2)

def Gmax (g : Bool → Bool → ℝ) := maximumCell (fun x y => |g x y|)
def Amin (g : Bool → Bool → ℝ) := min (maximumCell g) (maximumCell (fun x y => -g x y))
def kappa (g : Bool → Bool → ℝ) := Amin g / (4*(Amin g+Gmax g))

private theorem cell_le (g : Bool → Bool → ℝ) (x y : Bool) : g x y ≤ maximumCell g :=
  Finset.le_sup' (fun i : Bool × Bool => g i.1 i.2) (Finset.mem_univ (x,y))

private theorem max_cell_attained (g : Bool → Bool → ℝ) : ∃ x y, g x y = maximumCell g := by
  obtain ⟨⟨x,y⟩,_,h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Bool × Bool))) Finset.univ_nonempty (fun i => g i.1 i.2)
  exact ⟨x,y,h.symm⟩

private theorem general_anchor_contrast {C : Set (ℝ×ℝ)} (hC : Convex ℝ C)
    {x y c m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hxy : (x,y) ∈ C) (hc : (c,c) ∈ C)
    (hc0 : m ≤ |c|) (hsign : ((x+y)/2)*c ≤ 0) (hmid : |(x+y)/2| ≤ G) :
    ∃ z ∈ C, m/(4*(m+G))*|x-y| ≤ overlap z := by
  let A := (x+y)/2
  have hCpos : 0 < |c| := hm.trans_le hc0
  have hden : 0 < |c|+|A| := add_pos_of_pos_of_nonneg hCpos (abs_nonneg _)
  let t := |c|/(|c|+|A|)
  have ht0 : 0 ≤ t := div_nonneg hCpos.le hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith [abs_nonneg A])
  have htm : t*(|c|+|A|) = |c| := div_mul_cancel₀ _ hden.ne'
  let z : ℝ×ℝ := (1-t) • (c,c)+t • (x,y)
  have hz : z ∈ C := hC hc hxy (sub_nonneg.mpr ht1) ht0 (by ring)
  have hsum : z.1+z.2 = 0 := by
    change (1-t)*c+t*x+((1-t)*c+t*y) = 0
    change A*c ≤ 0 at hsign
    rcases (show c ≠ 0 from fun h => by simp [h] at hCpos).lt_or_gt with hneg | hpos
    · have hA : 0 ≤ A := nonneg_of_mul_nonpos_left hsign hneg
      rw [abs_of_neg hneg,abs_of_nonneg hA] at htm
      dsimp [A] at htm
      nlinarith only [htm]
    · have hA : A ≤ 0 := nonpos_of_mul_nonpos_left hsign hpos
      rw [abs_of_pos hpos,abs_of_nonpos hA] at htm
      dsimp [A] at htm
      nlinarith only [htm]
  have hratio : m/(m+G) ≤ t := by
    apply (div_le_div_iff₀ (by linarith : 0 < m+G) hden).2
    nlinarith only [mul_le_mul_of_nonneg_left hmid hm.le,mul_le_mul_of_nonneg_right hc0 hG]
  have he : z.2 = -z.1 := by linarith
  have hCost : overlap z = |z.1-z.2|/4 := by
    have haux : overlap z = overlap (z.1,-z.1) := by congr; exact Prod.ext rfl he
    rw [haux,overlap_antidiagonal,he,show z.1 - -z.1 = 2*z.1 by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hdiff : z.1-z.2 = t*(x-y) := by
    change (1-t)*c+t*x-((1-t)*c+t*y) = _
    ring
  refine ⟨z,hz,?_⟩
  rw [hCost,hdiff,abs_mul,abs_of_nonneg ht0]
  have hmG : m+G ≠ 0 := ne_of_gt (by linarith)
  rw [show m/(4*(m+G))*|x-y| = m/(m+G)*|x-y|/4 by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) (by norm_num)

theorem exact_graph_lower_every_pair (g : Bool → Bool → ℝ) {l : ℝ} {q : PairParams}
    (hl : 0 ≤ l) (hq : Feasible l q) (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0) :
    kappa g * max (mrow g l) (mcol g l) ≤ regretD g q := by
  let m := Amin g
  let G := Gmax g
  obtain ⟨a,b,ha⟩ := hp
  obtain ⟨a',b',ha'⟩ := hn
  have hm : 0 < m := lt_min (ha.trans_le (cell_le g a b))
    ((neg_pos.mpr ha').trans_le (cell_le (fun x y => -g x y) a' b'))
  have hg (x y : Bool) : |g x y| ≤ G := cell_le (fun x y => |g x y|) x y
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg false false)
  have hk : 0 < kappa g := by change 0 < m/(4*(m+G)); positivity
  let C := convexHull ℝ (profilePairs g q)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hcompact : IsCompact C := (Set.finite_range _).isCompact_convexHull
  have hard_mem (a b : Bool) : (g a b,g a b) ∈ C := by
    apply subset_convexHull ℝ _
    refine ⟨(hard a,hard b),?_⟩
    cases a <;> cases b <;> simp [hard,forward,reverse,rootWeight,response]
  have pointBound (i j : Profile) : kappa g *
      |forward g q.a q.u i j-reverse g q.b q.v i j| ≤ regretD g q := by
    let x := forward g q.a q.u i j
    let y := reverse g q.b q.v i j
    have hx : |x| ≤ G := forward_abs hl hq.1 hq.2.2.1 hg i j
    have hy : |y| ≤ G := forward_abs hl hq.2.1 hq.2.2.2.1 (fun a b => hg b a) j i
    have hmid : |(x+y)/2| ≤ G := by
      have h := mix_abs_bound (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hx hy
      rwa [show (1-(1/2:ℝ))*x+(1/2:ℝ)*y=(x+y)/2 by ring] at h
    obtain ⟨c,hc,hc0,hsgn⟩ :
        ∃ c, (c,c) ∈ C ∧ m ≤ |c| ∧ ((x+y)/2)*c ≤ 0 := by
      by_cases hs : 0 ≤ (x+y)/2
      · obtain ⟨u,v,he⟩ := max_cell_attained (fun x y => -g x y)
        have hc : m ≤ -g u v := he.symm ▸ min_le_right _ _
        refine ⟨g u v,hard_mem u v,?_,mul_nonpos_of_nonneg_of_nonpos hs (by linarith)⟩
        exact hc.trans (neg_le_abs _)
      · obtain ⟨u,v,he⟩ := max_cell_attained g
        have hc : m ≤ g u v := he.symm ▸ min_le_left _ _
        exact ⟨g u v,hard_mem u v,hc.trans (le_abs_self _),
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (hm.le.trans hc)⟩
    have hmem : (x,y) ∈ C := subset_convexHull ℝ _ ⟨(i,j),rfl⟩
    obtain ⟨z,hz,hb⟩ := general_anchor_contrast hC hm hG hmem hc hc0 hsgn hmid
    exact hb.trans (le_csSup (hcompact.image overlap_continuous).bddAbove ⟨z,hz,rfl⟩)
  have H (i j) : |forward g q.a q.u i j - reverse g q.b q.v i j| ≤ regretD g q/kappa g :=
    (le_div_iff₀ hk).2 (by rw [mul_comm]; exact pointBound i j)
  have hb := (le_div_iff₀ hk).1 (original_profile_max_ge_edge_cost g hq H)
  rwa [mul_comm] at hb

/-- Theorem 10.2 on the original attained opposite-graph class. -/
theorem exact_original_graph_bounds (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0) :
    ∃ q, Feasible l q ∧ (∀ p, Feasible l p → regretD g q ≤ regretD g p) ∧
      kappa g * max (mrow g l) (mcol g l) ≤ regretD g q ∧
      regretD g q ≤ (mrow g l+mcol g l)/4 := by
  obtain ⟨z,hz,q,hq,hrel,hmin⟩ := exact_program_attained_graph_threshold g hl h3 hg hp hn
  have H (p) (hp : Feasible l p) : regretD g q ≤ regretD g p := hrel ▸ hmin p hp
  obtain ⟨r,hr,hupper⟩ := exact_graph_upper_witness g hl h3
  exact ⟨q,hq,H,exact_graph_lower_every_pair g hl.le hq hp hn,(H r hr).trans hupper⟩

#print axioms exact_graph_upper_witness
#print axioms exact_graph_lower_every_pair
#print axioms exact_original_graph_bounds
end
end O34
