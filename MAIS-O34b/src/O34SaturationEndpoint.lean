import O34SaturationGeometry
import Mathlib.Tactic.FieldSimp
namespace O34
noncomputable section

def Feasible (l : ℝ) (p : PairParams) : Prop :=
  Box l p.a ∧ Box l p.b ∧ (∀ x, Box l (p.u x)) ∧ (∀ y, Box l (p.v y)) ∧
    l ≤ |p.u true-p.u false| ∧ l ≤ |p.v true-p.v false|

private theorem weight01 {l a : ℝ} (hl : 0 ≤ l) (ha : Box l a) (α : Profile) :
    0 ≤ rootWeight a α ∧ rootWeight a α ≤ 1 := by
  have h0 := ha.1
  have h1 := ha.2
  cases α <;> norm_num [rootWeight] <;> constructor <;> linarith

private theorem scalar_box_mix {l x y t : ℝ} (hx : Box l x) (hy : Box l y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Box l (x+t*(y-x)) := by
  have hc := sub_nonneg.mpr ht1
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hy.1 ht0]
  · nlinarith only [mul_le_mul_of_nonneg_left hx.2 hc, mul_le_mul_of_nonneg_left hy.2 ht0]

private theorem mix_range {x y t : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    (hy : y ∈ Set.Icc (-1:ℝ) 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*x+t*y ∈ Set.Icc (-1:ℝ) 1 :=
  (convex_Icc (-1:ℝ) 1) hx hy (sub_nonneg.mpr ht1) ht0 (by ring)

private theorem response_range {l g0 g1 z : ℝ} (hl : 0 ≤ l) (hz : Box l z)
    (h0 : g0 ∈ Set.Icc (-1:ℝ) 1) (h1 : g1 ∈ Set.Icc (-1:ℝ) 1) (β : Profile) :
    response g0 g1 z β ∈ Set.Icc (-1:ℝ) 1 := by
  have hr := weight01 hl hz β
  cases β
  · exact h0
  · exact h1
  · convert mix_range h0 h1 hr.1 hr.2 using 1 <;> simp [rootWeight,response] <;> ring
  · convert mix_range h0 h1 hr.1 hr.2 using 1 <;> simp [rootWeight,response] <;> ring

private theorem overlap_le_one (z : ℝ × ℝ) (hz : z.1 ∈ Set.Icc (-1:ℝ) 1) :
    overlap z ≤ 1 := by
  unfold overlap
  split
  · norm_num
  · rename_i h
    have hp : 0 < |z.1|+|z.2| := by
      have hne : z.1 ≠ 0 := fun e => h (by simp [e])
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr hne) (abs_nonneg _)
    rw [abs_mul]
    apply (div_le_iff₀ hp).2
    have h' : |z.1| ≤ 1 := abs_le.mpr hz
    have hm := mul_le_mul_of_nonneg_right h' (abs_nonneg z.2)
    linarith only [hm, abs_nonneg z.1]

private theorem overlap_bdd (g : Bool → Bool → ℝ) (p : PairParams) {l : ℝ}
    (hl : 0 ≤ l) (ha : Box l p.a) (hu : ∀ x, Box l (p.u x))
    (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1) :
    BddAbove (overlap '' convexHull ℝ (profilePairs g p)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have hc : Convex ℝ (L ⁻¹' Set.Icc (-1:ℝ) 1) := (convex_Icc (-1:ℝ) 1).linear_preimage L
  have hsub : convexHull ℝ (profilePairs g p) ⊆ L ⁻¹' Set.Icc (-1:ℝ) 1 := by
    apply convexHull_min _ hc
    rintro z ⟨⟨α,β⟩,rfl⟩
    have hα := weight01 hl ha α
    exact mix_range (response_range hl (hu false) (hg false false) (hg false true) β)
      (response_range hl (hu true) (hg true false) (hg true true) β) hα.1 hα.2
  refine ⟨1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact overlap_le_one z (hsub hz)

private theorem coeff01 {l d : ℝ} (hl : 0 < l) (hd : l ≤ |d|) :
    0 ≤ l/|d| ∧ l/|d| ≤ 1 := by
  have hh := hl.trans_le hd
  exact ⟨div_nonneg hl.le (abs_nonneg _),(div_le_iff₀ hh).2 (by simpa using hd)⟩

theorem exact_saturation_nonincrease (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (p : PairParams) (hp : Feasible l p) :
    ∃ q, Sat l q ∧ regretD g q ≤ regretD g p := by
  rcases hp with ⟨ha,hb,hu,hv,hdu,hdv⟩
  let t := l/|p.u true-p.u false|
  let s := l/|p.v true-p.v false|
  have ht := coeff01 hl hdu
  have hs := coeff01 hl hdv
  have habs {d : ℝ} (h : l ≤ |d|) : |(l/|d|)*d| = l := by
    rw [abs_mul,abs_of_nonneg (coeff01 hl h).1]
    exact div_mul_cancel₀ _ (ne_of_gt (hl.trans_le h))
  refine ⟨contract p t s,⟨ha,hb,fun x => scalar_box_mix hb (hu x) ht.1 ht.2,
    fun y => scalar_box_mix ha (hv y) hs.1 hs.2,?_,?_⟩,?_⟩
  · change |(p.b+t*(p.u true-p.b))-(p.b+t*(p.u false-p.b))| = l
    rw [show (p.b+t*(p.u true-p.b))-(p.b+t*(p.u false-p.b)) = t*(p.u true-p.u false) by ring]
    exact habs hdu
  · change |(p.a+s*(p.v true-p.a))-(p.a+s*(p.v false-p.a))| = l
    rw [show (p.a+s*(p.v true-p.a))-(p.a+s*(p.v false-p.a)) = s*(p.v true-p.v false) by ring]
    exact habs hdv
  · unfold regretD
    refine csSup_le_csSup (overlap_bdd g p hl.le ha hu hg) ?_
      (Set.image_mono (contraction_profile_hull_subset g p hl.le ha hb ht.1 ht.2 hs.1 hs.2))
    let i : Profile × Profile := (.hard0,.hard0)
    let z := point g (contract p t s) i.1 i.2
    exact ⟨overlap z,z,subset_convexHull ℝ _ ⟨i,rfl⟩,rfl⟩

theorem exact_feasible_to_positive_nonincrease (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (p : PairParams) (h : Feasible l p) :
    ∃ q, Pos l q ∧ regretD g q ≤ regretD g p := by
  obtain ⟨q,hq,hval⟩ := exact_saturation_nonincrease g hl hg p h
  obtain ⟨r,hr,he⟩ := saturated_to_positive_cell g hq
  exact ⟨r,hr,he.le.trans hval⟩

#print axioms exact_saturation_nonincrease
#print axioms exact_feasible_to_positive_nonincrease
end
end O34
