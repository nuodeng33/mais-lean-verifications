import O34ZeroMixture
namespace O34
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem mixDot_bound {z q : I → ℝ} (hq : q ∈ stdSimplex ℝ I)
    {B : ℝ} (hB : ∀ i, |z i| ≤ B) : |mixDot z q| ≤ B := by
  unfold mixDot
  calc
    _ ≤ ∑ i, |q i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, q i* |z i| := by simp [abs_mul,abs_of_nonneg (hq.1 _)]
    _ ≤ ∑ i, q i*B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hB i) (hq.1 i))
    _ = B := by rw [← Finset.sum_mul,hq.2,one_mul]

theorem zeroSupport_bounds (v z : I → ℝ) (hplus : ∃ i, 0 < v i) (hminus : ∃ i, v i < 0)
    {B : ℝ} (hB : ∀ i, |z i| ≤ B) : 0 ≤ zeroSupport v z ∧ zeroSupport v z ≤ B := by
  obtain ⟨q,hq,he⟩ := zeroSupport_attains v z hplus hminus
  rw [← he]
  exact ⟨abs_nonneg _,mixDot_bound hq.1 hB⟩

theorem zeroSupport_upper_at (v z q : I → ℝ) (hq : q ∈ zeroMixture v) :
    |mixDot z q| ≤ zeroSupport v z :=
  le_csSup ((zeroMixture_compact v).image (mixDot_continuous z).abs).bddAbove ⟨q,hq,rfl⟩

def diagPoint (v z : I → ℝ) (ε : ℝ) (q : I → ℝ) : ℝ×ℝ :=
  (mixDot v q,mixDot v q+ε*mixDot z q)

def diagMap (v z : I → ℝ) (ε : ℝ) : (I → ℝ) →ₗ[ℝ] (ℝ×ℝ) :=
  ∑ i, (LinearMap.proj (R:=ℝ) i).smulRight (v i,v i+ε*z i)

theorem diagMap_eq (v z q : I → ℝ) (ε : ℝ) :
    diagMap v z ε q = diagPoint v z ε q := by
  ext <;> simp [diagMap,diagPoint,mixDot,Prod.fst_sum,Prod.snd_sum,Finset.sum_add_distrib,mul_add,Finset.mul_sum] <;>
    (apply Finset.sum_congr rfl; intro i _; ring)

theorem exact_diag_hull (v z : I → ℝ) (ε : ℝ) :
    diagPoint v z ε '' stdSimplex ℝ I =
      convexHull ℝ (range (fun i => (v i,v i+ε*z i))) := by
  classical
  have he : diagPoint v z ε = diagMap v z ε := funext fun q => (diagMap_eq v z q ε).symm
  rw [he,← convexHull_rangle_single_eq_stdSimplex,LinearMap.image_convexHull,← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  rw [Function.comp_apply,diagMap_eq]
  simp [diagPoint,mixDot_vertex]

private theorem overlap_diag_upper (a b ε : ℝ) :
    overlap (a,a+ε*b) ≤ |ε| * |b|/4 := by
  have h := overlap_quarter_difference a (a+ε*b)
  rwa [show a-(a+ε*b) = -(ε*b) by ring,abs_neg,abs_mul] at h

private theorem crossing_slab (a b ε : ℝ) (h : a*(a+ε*b) < 0) :
    |a| ≤ |ε| * |b| := by
  rw [← abs_mul]
  rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_pos h₁,abs_of_neg (show ε*b < 0 by linarith)]
    linarith
  · rw [abs_of_neg h₁,abs_of_pos (show 0 < ε*b by linarith)]
    linarith

theorem diag_overlap_uniform_upper
    (v z q : I → ℝ) (ε : ℝ) (hq : q ∈ stdSimplex ℝ I)
    {m B : ℝ} (hm : 0 < m) (hp : ∃ i, m ≤ v i) (hn : ∃ i, v i ≤ -m)
    (hB : ∀ i, |z i| ≤ B) :
    overlap (diagPoint v z ε q) ≤ |ε|/4 * (zeroSupport v z + 2*B^2* |ε|/m) := by
  classical
  have hplus : ∃ i, 0 < v i := by obtain ⟨i,h⟩ := hp; exact ⟨i,hm.trans_le h⟩
  have hminus : ∃ i, v i < 0 := by obtain ⟨i,h⟩ := hn; exact ⟨i,by linarith⟩
  have hS := zeroSupport_bounds v z hplus hminus hB
  have hB0 : 0 ≤ B := hS.1.trans hS.2
  let a := mixDot v q
  let b := mixDot z q
  change overlap (a,a+ε*b) ≤ _
  by_cases h : 0 ≤ a*(a+ε*b)
  · simp only [overlap,h,if_true]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) (add_nonneg hS.1 (by positivity))
  · have ha0 : a ≠ 0 := fun he => h (by simp [he])
    have hslab := (crossing_slab a b ε (lt_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_left (mixDot_bound hq hB) (abs_nonneg ε))
    have ha : ∃ i, a*v i < 0 ∧ m ≤ |v i| := by
      rcases ha0.lt_or_gt with hneg | hpos
      · obtain ⟨i,hi⟩ := hp
        exact ⟨i,mul_neg_of_neg_of_pos hneg (hm.trans_le hi),hi.trans (le_abs_self _)⟩
      · obtain ⟨i,hi⟩ := hn
        refine ⟨i,mul_neg_of_pos_of_neg hpos (by linarith),?_⟩
        rw [abs_of_nonpos (by linarith : v i ≤ 0)]
        linarith
    obtain ⟨i,hi,hmi⟩ := ha
    obtain ⟨r,hr,he⟩ := zeroMixture_repair v z q hq i hi m hm hmi B
      (mixDot_bound hq hB) (hB i)
    have hb : |b| ≤ zeroSupport v z + 2*B^2* |ε|/m := by
      calc
        _ ≤ |b-mixDot z r|+|mixDot z r| := by
          have ht := abs_add_le (b-mixDot z r) (mixDot z r)
          simpa only [sub_add_cancel] using ht
        _ ≤ 2*B* |a|/m+zeroSupport v z := add_le_add he (zeroSupport_upper_at v z r hr)
        _ ≤ _ := by
          have hh := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hslab (by positivity : 0 ≤ 2*B)) hm.le
          calc
            _ ≤ 2*B*(|ε| *B)/m+zeroSupport v z := add_le_add_right hh _
            _ = _ := by ring
    calc
      _ ≤ |ε| * |b|/4 := overlap_diag_upper a b ε
      _ = |ε|/4* |b| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem diagonal_gauge_uniform_upper
    (v z : I → ℝ) (ε : ℝ)
    {m B : ℝ} (hm : 0 < m) (hp : ∃ i, m ≤ v i) (hn : ∃ i, v i ≤ -m)
    (hB : ∀ i, |z i| ≤ B) :
    finitePairGauge v (fun i => v i+ε*z i) ≤ |ε|/4*(zeroSupport v z+2*B^2* |ε|/m) := by
  obtain ⟨i,hi⟩ := hp
  letI : Nonempty I := ⟨i⟩
  obtain ⟨x,hx,he⟩ := finite_pair_gauge_attains v (fun i => v i+ε*z i)
  rw [← exact_diag_hull] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  rw [← he]
  exact diag_overlap_uniform_upper v z q ε hq hm ⟨i,hi⟩ hn hB

#print axioms exact_diag_hull
#print axioms diagonal_gauge_uniform_upper
end
end O34
