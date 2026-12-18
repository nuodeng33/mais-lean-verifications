import O34GraphZeroLocus

namespace O34
open Set
noncomputable section

def signedEdgeCost (l x y : ℝ) : ℝ := l * |x| * |y| / (|x| + |y|)

def mrow (g : Bool → Bool → ℝ) (l : ℝ) : ℝ := signedEdgeCost l (rowGap g false) (rowGap g true)
def mcol (g : Bool → Bool → ℝ) (l : ℝ) : ℝ := signedEdgeCost l (colGap g false) (colGap g true)

theorem signedEdgeCost_zero_branch (l x y : ℝ) :
    signedEdgeCost l x y = if x*y=0 then 0 else l*|x*y|/(|x|+|y|) := by
  by_cases h : x*y=0
  · rcases mul_eq_zero.mp h with h' | h' <;> simp [signedEdgeCost,h']
  · simp [signedEdgeCost,h,abs_mul,mul_assoc]

private theorem weighted_edge_bound {l x y b0 b1 b : ℝ}
    (h : l ≤ |b1-b0|) :
    signedEdgeCost l x y ≤ max (|x*(b0-b)|) (|y*(b1-b)|) := by
  unfold signedEdgeCost
  by_cases hxy : 0 < |x|+|y|
  · apply (div_le_iff₀ hxy).2
    have h0 := mul_le_mul_of_nonneg_right (le_max_left (|x*(b0-b)|) (|y*(b1-b)|)) (abs_nonneg y)
    have h1 := mul_le_mul_of_nonneg_right (le_max_right (|x*(b0-b)|) (|y*(b1-b)|)) (abs_nonneg x)
    simp only [abs_mul] at h0 h1
    have hb : |b1-b0| ≤ |b0-b|+|b1-b| := by
      rw [show b1-b0=(b1-b)-(b0-b) by ring,add_comm]
      exact abs_sub _ _
    have H := mul_le_mul_of_nonneg_right (h.trans hb) (mul_nonneg (abs_nonneg x) (abs_nonneg y))
    simp only [abs_mul] 
    calc
      l * |x| * |y| = l * (|x| * |y|) := by ring
      _ ≤ (|b0-b|+|b1-b|) * (|x| *|y|) := H
      _ = |x| *|b0-b| *|y| + |y| *|b1-b| *|x| := by ring
      _ ≤ _ := by rw [mul_add]; exact (add_le_add h0 h1).trans_eq (add_comm _ _)
  · have hx : x=0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    rw [hx]
    simp only [abs_zero,mul_zero,zero_mul,zero_div]
    exact (abs_nonneg _).trans (le_max_right _ _)

private theorem opposite_row_delta (g : Bool → Bool → ℝ) (q : PairParams) (x : Bool) :
    forward g q.a q.u (hard x) .idle - reverse g q.b q.v (hard x) .idle =
      (q.u x-q.b)*rowGap g x := by
  cases x <;> simp [hard,forward,reverse,rootWeight,response,rowGap] <;> ring

private theorem opposite_col_delta (g : Bool → Bool → ℝ) (q : PairParams) (x : Bool) :
    forward g q.a q.u .idle (hard x) - reverse g q.b q.v .idle (hard x) =
      -((q.v x-q.a)*colGap g x) := by
  cases x <;> simp [hard,forward,reverse,rootWeight,response,colGap] <;> ring

theorem original_profile_max_ge_edge_cost (g : Bool → Bool → ℝ) {l : ℝ} {q : PairParams}
    (hq : Feasible l q) {M : ℝ}
    (hM : ∀ i j, |forward g q.a q.u i j - reverse g q.b q.v i j| ≤ M) :
    max (mrow g l) (mcol g l) ≤ M := by
  apply max_le
  · apply (weighted_edge_bound (x := rowGap g false) (y := rowGap g true)
        (b := q.b) hq.2.2.2.2.1).trans
    apply max_le
    · simpa only [opposite_row_delta,mul_comm] using hM (hard false) .idle
    · simpa only [opposite_row_delta,mul_comm] using hM (hard true) .idle
  · apply (weighted_edge_bound (x := colGap g false) (y := colGap g true)
        (b := q.a) hq.2.2.2.2.2).trans
    apply max_le
    · simpa only [opposite_col_delta,abs_neg,mul_comm] using hM .idle (hard false)
    · simpa only [opposite_col_delta,abs_neg,mul_comm] using hM .idle (hard true)

/-- Lower sharp weighted two-point radius is attained at the weighted center;
both zero-weight cases are included in the same box-corner construction. -/
theorem edge_weighted_center_witness {l : ℝ} (hl : 0 < l) (h3 : l ≤ 1/3)
    (x y : ℝ) : ∃ b ∈ Icc l (1-l),
      |x*(l-b)| ≤ signedEdgeCost l x y ∧ |y*(2*l-b)| ≤ signedEdgeCost l x y := by
  by_cases h : 0 < |x|+|y|
  · let b := l+l*|y|/(|x|+|y|)
    have h0 : 0 ≤ l*|y|/(|x|+|y|) := div_nonneg (mul_nonneg hl.le (abs_nonneg _)) h.le
    have h1 : l*|y|/(|x|+|y|) ≤ l := (div_le_iff₀ h).2
      (by nlinarith only [mul_nonneg hl.le (abs_nonneg x)])
    refine ⟨b,⟨by dsimp [b]; linarith,by dsimp [b]; linarith⟩,?_⟩
    have hd : l-b = -(l*|y|/(|x|+|y|)) := by dsimp [b]; ring
    have hd' : 2*l-b = l*|x|/(|x|+|y|) := by dsimp [b]; field_simp; ring
    constructor
    · rw [hd,abs_mul,abs_neg,abs_of_nonneg h0]
      unfold signedEdgeCost
      exact le_of_eq (by ring)
    · rw [hd',abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg hl.le (abs_nonneg x)) h.le)]
      unfold signedEdgeCost
      exact le_of_eq (by ring)
  · have hx : x=0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    have hy : y=0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    exact ⟨l,⟨le_rfl,by linarith⟩,by simp [hx,hy,signedEdgeCost]⟩

#print axioms signedEdgeCost_zero_branch
#print axioms original_profile_max_ge_edge_cost
#print axioms edge_weighted_center_witness
end
end O34
