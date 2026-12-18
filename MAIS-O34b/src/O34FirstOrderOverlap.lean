import O34PairGaugeAttainment
namespace O34
noncomputable section
open Set

/-- The exact factor 1/4 in the upper half of original Thm 7.2. -/
theorem overlap_quarter_difference (x y : ℝ) :
    overlap (x,y) ≤ |x-y|/4 := by
  unfold overlap
  split
  · exact div_nonneg (abs_nonneg _) (by norm_num)
  · rename_i h
    have hn := lt_of_not_ge h
    have hden : 0 < |x|+|y| := add_pos_of_pos_of_nonneg
      (abs_pos.mpr (fun he => h (by simp [he]))) (abs_nonneg _)
    have he : |x-y| = |x|+|y| := by
      rcases mul_neg_iff.mp hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · simp only [abs_of_pos hx,abs_of_neg hy,abs_of_pos (sub_pos.mpr (hy.trans hx))]
        ring
      · simp only [abs_of_neg hx,abs_of_pos hy,abs_of_neg (sub_neg.mpr (hx.trans hy))]
        ring
    rw [he,abs_mul]
    apply (div_le_iff₀ hden).2
    nlinarith only [sq_nonneg (|x|-|y|)]

theorem overlap_antidiagonal (x : ℝ) : overlap (x,-x) = |x|/2 := by
  by_cases hx : x = 0
  · simp [hx,overlap]
  have hn : x*(-x) < 0 := by
    rw [mul_neg]
    exact neg_neg_of_pos (mul_self_pos.mpr hx)
  have hpos := abs_pos.mpr hx
  simp only [overlap,not_le.mpr hn,if_false,abs_mul,abs_neg]
  apply (div_eq_iff (show |x|+|x| ≠ 0 by linarith)).2
  ring

/-- Original opposite-anchor interpolation for one finite transform.
b is the directional gap at a zero mixture; c is the directional
gap at the chosen hard anchor with base gap a. -/
theorem balancing_anchor_exact (a b c ε : ℝ) (hsign : a*(ε*b) < 0)
    (hshift : |ε*(c-b)| ≤ |a|) (hmass : |ε*b| ≤ |a|) :
    ∃ t ∈ Icc (0:ℝ) 1,
      t*a + ((1-t)*(ε*b)+t*(a+ε*c)) = 0 ∧
      overlap (t*a,(1-t)*(ε*b)+t*(a+ε*c)) =
        |ε*b| * |a|/(2*|2*a+ε*(c-b)|) := by
  let d := 2*a+ε*(c-b)
  have hD : |a| ≤ |d| := by
    have htriangle := abs_add_le d (-(ε*(c-b)))
    rw [show d + -(ε*(c-b)) = 2*a by dsimp [d]; ring,abs_neg,abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at htriangle
    linarith
  have ha : a ≠ 0 := by intro e; simp [e] at hsign
  have hd : d ≠ 0 := by
    intro e
    rw [e,abs_zero] at hD
    exact (not_lt_of_ge hD) (abs_pos.mpr ha)
  let t := -(ε*b)/d
  have ht0 : 0 ≤ t := by
    rcases mul_neg_iff.mp hsign with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · have hh := (abs_le.mp hshift).1
      rw [abs_of_pos ha'] at hh
      have hd' : 0 < d := by dsimp [d]; linarith
      exact div_nonneg (neg_nonneg.mpr hb'.le) hd'.le
    · have hh := (abs_le.mp hshift).2
      rw [abs_of_neg ha'] at hh
      have hd' : d < 0 := by dsimp [d]; linarith
      exact div_nonneg_of_nonpos (neg_nonpos.mpr hb'.le) hd'.le
  have ht1 : t ≤ 1 := by
    rw [← abs_of_nonneg ht0,show |t| = |ε*b|/|d| by dsimp [t]; rw [abs_div,abs_neg]]
    exact (div_le_iff₀ (abs_pos.mpr hd)).2 (by simpa using hmass.trans hD)
  have hmul : t*d = -(ε*b) := div_mul_cancel₀ _ hd
  have he : t*a + ((1-t)*(ε*b)+t*(a+ε*c)) = 0 := by
    dsimp [d] at hmul
    nlinarith only [hmul]
  refine ⟨t,⟨ht0,ht1⟩,he,?_⟩
  rw [show (1-t)*(ε*b)+t*(a+ε*c) = -(t*a) by linarith only [he],overlap_antidiagonal,abs_mul]
  rw [show |t| = |ε*b|/|d| by dsimp [t]; rw [abs_div,abs_neg]]
  change |ε*b|/|d| * |a|/2 = |ε*b| * |a|/(2*|d|)
  ring

#print axioms overlap_quarter_difference
#print axioms balancing_anchor_exact
end
end O34
