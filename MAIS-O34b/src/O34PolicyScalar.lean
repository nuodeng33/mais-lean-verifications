import O34ProgramAttainment
namespace O34
noncomputable section
open Set

def actionRegret (x p : ℝ) : ℝ := max x 0-p*x

def commonAction (x y : ℝ) : ℝ :=
  if 0 < x ∧ y < 0 then x/(x-y)
  else if 0 < y ∧ x < 0 then y/(y-x)
  else if 0 < max x y then 1 else 0

private theorem opposite (x y : ℝ) (hx : 0 < x) (hy : y < 0) :
    overlap (x,y) = x*(-y)/(x-y) := by
  have h := mul_neg_of_pos_of_neg hx hy
  simp [overlap,not_le.mpr h,abs_of_neg h,abs_of_pos hx,abs_of_neg hy,sub_eq_add_neg]

private theorem opposite_attains (x y : ℝ) (hx : 0 < x) (hy : y < 0) :
    commonAction x y ∈ Icc (0:ℝ) 1 ∧
    actionRegret x (commonAction x y) = overlap (x,y) ∧
    actionRegret y (commonAction x y) = overlap (x,y) := by
  have hd : 0 < x-y := by linarith
  rw [opposite x y hx hy]
  simp only [commonAction,if_pos (show 0 < x ∧ y < 0 from ⟨hx,hy⟩)]
  refine ⟨⟨div_nonneg hx.le hd.le,(div_le_iff₀ hd).2 (by linarith)⟩,?_,?_⟩
  · rw [actionRegret,max_eq_left hx.le]
    field_simp [hd.ne']
    ring
  · rw [actionRegret,max_eq_right hy.le]
    field_simp [hd.ne']
    ring

private theorem overlap_comm (x y : ℝ) : overlap (x,y) = overlap (y,x) := by
  simp only [overlap]
  rw [mul_comm x y,add_comm |x| |y|]

theorem common_action_exact (x y : ℝ) :
    commonAction x y ∈ Icc (0:ℝ) 1 ∧
    max (actionRegret x (commonAction x y)) (actionRegret y (commonAction x y)) = overlap (x,y) := by
  by_cases H : 0 < x ∧ y < 0
  · obtain ⟨hp,hx,hy⟩ := opposite_attains x y H.1 H.2
    exact ⟨hp,by rw [hx,hy,max_self]⟩
  by_cases K : 0 < y ∧ x < 0
  · obtain ⟨hp,hy,hx⟩ := opposite_attains y x K.1 K.2
    have he : commonAction x y = commonAction y x := by simp [commonAction,H,K]
    rw [he,overlap_comm x y]
    exact ⟨hp,by rw [hx,hy,max_self]⟩
  · by_cases h : 0 < max x y
    · have hh := lt_max_iff.mp h
      have hx : 0 ≤ x := by
        rcases hh with h1|h2
        · exact h1.le
        · exact le_of_not_gt (fun e => K ⟨h2,e⟩)
      have hy : 0 ≤ y := by
        rcases hh with h1|h2
        · exact le_of_not_gt (fun e => H ⟨h1,e⟩)
        · exact h2.le
      simp [commonAction,H,K,h,actionRegret,max_eq_left hx,max_eq_left hy,overlap,
        mul_nonneg hx hy]
    · have hh := max_le_iff.mp (le_of_not_gt h)
      simp [commonAction,H,K,h,actionRegret,max_eq_right hh.1,max_eq_right hh.2,
        overlap,mul_nonneg_of_nonpos_of_nonpos hh.1 hh.2]

private theorem opposite_lower (x y p : ℝ) (hx : 0 < x) (hy : y < 0) :
    overlap (x,y) ≤ max (actionRegret x p) (actionRegret y p) := by
  rw [opposite x y hx hy]
  have hd : 0 < x-y := by linarith
  by_cases h : p ≤ x/(x-y)
  · have hm := (le_div_iff₀ hd).mp h
    apply le_trans _ (le_max_left _ _)
    rw [actionRegret,max_eq_left hx.le]
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_le_mul_of_nonneg_left hm hx.le]
  · have hm := (div_le_iff₀ hd).mp (le_of_not_ge h)
    apply le_trans _ (le_max_right _ _)
    rw [actionRegret,max_eq_right hy.le]
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_le_mul_of_nonneg_left hm (neg_nonneg.mpr hy.le)]

theorem common_action_lower (x y p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    overlap (x,y) ≤ max (actionRegret x p) (actionRegret y p) := by
  by_cases h : 0 ≤ x*y
  · simp only [overlap,h,if_true]
    apply le_trans _ (le_max_left _ _)
    unfold actionRegret
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
      nlinarith only [mul_le_mul_of_nonneg_right hp.2 hx]
    · rw [max_eq_right (le_of_not_ge hx)]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hp.1 (le_of_not_ge hx)]
  · rcases mul_neg_iff.mp (lt_of_not_ge h) with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact opposite_lower x y p hx hy
    · rw [overlap_comm, max_comm]
      exact opposite_lower y x p hy hx

#print axioms common_action_exact
#print axioms common_action_lower
end
end O34
