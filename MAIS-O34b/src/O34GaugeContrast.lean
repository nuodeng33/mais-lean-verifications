import O34RadiusSlopeUsage
namespace O34
noncomputable section
open Set

private theorem anti_cost (z : ℝ×ℝ) (h : z.1+z.2 = 0) :
    overlap z = |z.1-z.2|/4 := by
  have he : z.2 = -z.1 := by linarith
  rcases z with ⟨x,y⟩
  change y = -x at he
  subst y
  rw [overlap_antidiagonal]
  change |x|/2 = |x- -x|/4
  rw [show x- -x = 2*x by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem point_anchor_contrast {C : Set (ℝ×ℝ)} (hC : Convex ℝ C)
    {x y c m : ℝ} (hm : 0 < m) (hxy : (x,y) ∈ C) (hc : (c,c) ∈ C)
    (hc0 : m ≤ |c|) (hsign : ((x+y)/2)*c ≤ 0) (hmid : |(x+y)/2| ≤ 1) :
    ∃ z ∈ C, m/(4*(1+m))* |x-y| ≤ overlap z := by
  let A := (x+y)/2
  have hCpos : 0 < |c| := hm.trans_le hc0
  have hden : 0 < |c|+|A| := add_pos_of_pos_of_nonneg hCpos (abs_nonneg _)
  let t := |c|/(|c|+|A|)
  have ht0 : 0 ≤ t := div_nonneg hCpos.le hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith [abs_nonneg A])
  have htm := div_mul_cancel₀ |c| hden.ne'
  have htm' : t*(|c|+|A|) = |c| := htm
  let z : ℝ×ℝ := (1-t) • (c,c)+t • (x,y)
  have hz : z ∈ C := hC hc hxy (sub_nonneg.mpr ht1) ht0 (by ring)
  have hsum : z.1+z.2 = 0 := by
    change (1-t)*c+t*x+((1-t)*c+t*y) = 0
    change A*c ≤ 0 at hsign
    rcases (show c ≠ 0 from fun h => by simp [h] at hCpos).lt_or_gt with hneg | hpos
    · have hA : 0 ≤ A := nonneg_of_mul_nonpos_left hsign hneg
      rw [abs_of_neg hneg,abs_of_nonneg hA] at htm'
      dsimp [A] at htm'
      nlinarith only [htm']
    · have hA : A ≤ 0 := nonpos_of_mul_nonpos_left hsign hpos
      rw [abs_of_pos hpos,abs_of_nonpos hA] at htm'
      dsimp [A] at htm'
      nlinarith only [htm']
  have hratio : m/(1+m) ≤ t := by
    apply (div_le_div_iff₀ (show 0 < 1+m by linarith) hden).2
    have hh := mul_le_mul_of_nonneg_left hmid hm.le
    nlinarith only [hh,hc0]
  refine ⟨z,hz,?_⟩
  rw [anti_cost z hsum]
  have hdiff : z.1-z.2 = t*(x-y) := by
    change (1-t)*c+t*x-((1-t)*c+t*y) = _
    ring
  rw [hdiff,abs_mul,abs_of_nonneg ht0]
  calc
    _ = (m/(1+m))* |x-y|/4 := by
      field_simp [show (1+m) ≠ 0 by linarith]
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) (by norm_num)

theorem exact_gauge_anchored_contrast {I : Type*} [Finite I] (v w : I → ℝ)
    {m : ℝ} (hm : 0 < m)
    (hp : ∃ i, v i = w i ∧ m ≤ v i) (hn : ∃ i, v i = w i ∧ v i ≤ -m)
    (H : ∀ i, v i ∈ Icc (-1:ℝ) 1 ∧ w i ∈ Icc (-1:ℝ) 1) (i : I) :
    m/(4*(1+m))* |v i-w i| ≤ finitePairGauge v w := by
  let C := convexHull ℝ (range (fun i => (v i,w i)))
  have hC := convex_convexHull ℝ (range (fun i => (v i,w i)))
  have hi : (v i,w i) ∈ C := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hmid : |(v i+w i)/2| ≤ 1 := abs_le.mpr
    ⟨by linarith [(H i).1.1,(H i).2.1],by linarith [(H i).1.2,(H i).2.2]⟩
  obtain ⟨c,hc,hcm,hs⟩ : ∃ c, (c,c) ∈ C ∧ m ≤ |c| ∧ ((v i+w i)/2)*c ≤ 0 := by
    by_cases h : 0 ≤ (v i+w i)/2
    · obtain ⟨j,he,hj⟩ := hn
      refine ⟨v j,?_,?_,mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩
      · exact subset_convexHull ℝ _ ⟨j,by simp [he]⟩
      · rw [abs_of_nonpos (by linarith : v j ≤ 0)]
        linarith
    · obtain ⟨j,he,hj⟩ := hp
      exact ⟨v j,subset_convexHull ℝ _ ⟨j,by simp [he]⟩,hj.trans (le_abs_self _),
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hm.le.trans hj)⟩
  obtain ⟨z,hz,he⟩ := point_anchor_contrast hC hm hi hc hcm hs hmid
  have hcomp : IsCompact C := (Set.finite_range _).isCompact_convexHull
  exact he.trans (le_csSup (hcomp.image overlap_continuous).bddAbove ⟨z,hz,rfl⟩)

theorem exact_gauge_zero_iff {I : Type*} [Finite I] [Nonempty I] (v w : I → ℝ)
    {m : ℝ} (hm : 0 < m)
    (hp : ∃ i, v i = w i ∧ m ≤ v i) (hn : ∃ i, v i = w i ∧ v i ≤ -m)
    (H : ∀ i, v i ∈ Icc (-1:ℝ) 1 ∧ w i ∈ Icc (-1:ℝ) 1) :
    finitePairGauge v w = 0 ↔ v = w := by
  constructor
  · intro h
    funext i
    have hh := exact_gauge_anchored_contrast v w hm hp hn H i
    rw [h] at hh
    have hm' : 0 < m/(4*(1+m)) := by positivity
    have hz := abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh hm')
    exact sub_eq_zero.mp hz
  · rintro rfl
    obtain ⟨z,hz,he⟩ := finite_pair_gauge_attains v v
    rw [← he]
    have hC : Convex ℝ {w : ℝ×ℝ | w.1 = w.2} := by
      intro x hx y hy a b ha hb hab
      change x.1 = x.2 at hx
      change y.1 = y.2 at hy
      change a*x.1+b*y.1 = a*x.2+b*y.2
      rw [hx,hy]
    have hsub : convexHull ℝ (range (fun i => (v i,v i))) ⊆ {w : ℝ×ℝ | w.1 = w.2} :=
      convexHull_min (by rintro _ ⟨i,rfl⟩; rfl) hC
    have hz' := hsub hz
    change z.1 = z.2 at hz'
    simp [overlap,hz',mul_self_nonneg]

#print axioms exact_gauge_anchored_contrast
#print axioms exact_gauge_zero_iff
end
end O34
