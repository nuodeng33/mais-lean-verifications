import O34PairSegmentActual

namespace O34
open Set
open MAIS_O34Segment
noncomputable section

private theorem continuous_actual_segment_score
    (g : Bool → Bool → ℝ) (p : PairParams) (i j : Prof) :
    Continuous (fun r : ℝ => overlap (pointOnSegment g p i j r)) := by
  apply overlap_continuous.comp
  unfold pointOnSegment
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- A strict violation on the full real simplex has a two-profile rational
query witness. This does not assert a finite adaptive query algorithm. -/
theorem strict_original_regret_violation_has_rational_query
    (g : Bool → Bool → ℝ) (p : PairParams)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) {δ : ℝ}
    (hd : δ < regretD g p) :
    ∃ (i j : Prof) (r : ℚ), (r:ℝ) ∈ Icc (0:ℝ) 1 ∧ δ < overlap (pointOnSegment g p i j (r:ℝ)) := by
  obtain ⟨i,j,t,ht,m⟩ := actual_two_profile_attains_regret g p hplus hminus
  have hS : δ < overlap (pointOnSegment g p i j t) := m.symm ▸ hd
  by_cases h0 : t = 0
  · refine ⟨i,j,0,by simp,?_⟩
    simpa [h0] using hS
  by_cases h1 : t = 1
  · refine ⟨i,j,1,by simp,?_⟩
    simpa [h1] using hS
  have tlt : t < 1 := lt_of_le_of_ne ht.2 h1
  have openScore : IsOpen {r : ℝ | δ < overlap (pointOnSegment g p i j r)} :=
    isOpen_lt continuous_const (continuous_actual_segment_score g p i j)
  obtain ⟨ε,hε,B⟩ := Metric.isOpen_iff.mp openScore t hS
  have H : t < min 1 (t+ε) := lt_min tlt (lt_add_of_pos_right _ hε)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn H
  have h1' : (r:ℝ) < 1 := hr'.trans_le (min_le_left _ _)
  have hδ' : (r:ℝ) < t+ε := hr'.trans_le (min_le_right _ _)
  refine ⟨i,j,r,⟨ht.1.trans hr.le,h1'.le⟩,B ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.le)]
  linarith

/-- Upper-bounding the score for every rational two-profile query is
exactly equivalent to the original all-mixtures common-policy condition. -/
theorem original_common_policy_iff_all_rational_two_profile_queries
    (g : Bool → Bool → ℝ) (p : PairParams)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) (δ : ℝ) :
    HasCommonFamily g p δ ↔
      ∀ (i j : Prof) (r : ℚ), (r:ℝ) ∈ Icc (0:ℝ) 1 →
        overlap (pointOnSegment g p i j (r:ℝ)) ≤ δ := by
  rw [common_policy_iff_regret_sublevel]
  constructor
  · exact fun H i j r hr => (actual_segment_le_regret g p i j hr).trans H
  · intro H
    by_contra Z
    obtain ⟨i,j,r,hr,V⟩ := strict_original_regret_violation_has_rational_query g p hplus hminus (lt_of_not_ge Z)
    exact (not_lt_of_ge (H i j r hr)) V

#print axioms strict_original_regret_violation_has_rational_query
#print axioms original_common_policy_iff_all_rational_two_profile_queries
end
end O34
