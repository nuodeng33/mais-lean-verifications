import O34PolicyGauge
namespace O34
noncomputable section
open Set Filter

private theorem overlap_ratio (z : ℝ×ℝ) :
    overlap z = max 0 (-(z.1*z.2))/(|z.1|+|z.2|) := by
  unfold overlap
  split
  · rename_i h
    rw [max_eq_left (neg_nonpos.mpr h),zero_div]
  · rename_i h
    rw [max_eq_right (neg_nonneg.mpr (lt_of_not_ge h).le),abs_of_neg (lt_of_not_ge h)]

private theorem overlap_nonneg (z : ℝ×ℝ) : 0 ≤ overlap z := by
  rw [overlap_ratio]
  exact div_nonneg (le_max_left _ _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem overlap_le_fst (z : ℝ×ℝ) : overlap z ≤ |z.1| := by
  unfold overlap
  split
  · exact abs_nonneg _
  · rename_i h
    have he : z.1 ≠ 0 := fun hz => h (by simp [hz])
    have hs : 0 < |z.1|+|z.2| := add_pos_of_pos_of_nonneg (abs_pos.mpr he) (abs_nonneg _)
    rw [abs_mul]
    apply (div_le_iff₀ hs).2
    nlinarith only [sq_nonneg |z.1|]

theorem overlap_continuous : Continuous overlap := by
  refine continuous_iff_continuousAt.2 ?_
  intro z
  by_cases h : z.1 = 0 ∧ z.2 = 0
  · have hz : overlap z = 0 := by simp [overlap,h.1]
    have ht : Tendsto (fun z : ℝ×ℝ => |z.1|) (nhds z) (nhds 0) := by
      have hh : ContinuousAt (fun z : ℝ×ℝ => |z.1|) z := continuous_fst.abs.continuousAt
      change Tendsto (fun z : ℝ×ℝ => |z.1|) (nhds z) (nhds |z.1|) at hh
      rw [h.1,abs_zero] at hh
      exact hh
    show Tendsto overlap (nhds z) (nhds (overlap z))
    rw [hz]
    exact squeeze_zero overlap_nonneg overlap_le_fst ht
  · have hn : |z.1|+|z.2| ≠ 0 := by
      intro he
      have hf := abs_nonneg z.1
      have hs := abs_nonneg z.2
      exact h ⟨abs_eq_zero.mp (by linarith),abs_eq_zero.mp (by linarith)⟩
    have hEq : overlap = fun z => max 0 (-(z.1*z.2))/(|z.1|+|z.2|) :=
      funext overlap_ratio
    rw [hEq]
    exact ((continuous_const.max (continuous_fst.mul continuous_snd).neg).continuousAt).div
      ((continuous_fst.abs.add continuous_snd.abs).continuousAt) hn

def finitePairGauge {I : Type*} (v w : I → ℝ) : ℝ :=
  sSup (overlap '' convexHull ℝ (range (fun i => (v i,w i))))

/-- Actual pair-hull gauge is a maximum also for general pairs of finite
transforms, so the later diagonal perturbation need not stay in the model class. -/
theorem finite_pair_gauge_attains {I : Type*} [Finite I] [Nonempty I] (v w : I → ℝ) :
    ∃ z ∈ convexHull ℝ (range (fun i => (v i,w i))), overlap z = finitePairGauge v w := by
  have hc : IsCompact (convexHull ℝ (range (fun i => (v i,w i)))) :=
    (Set.finite_range _).isCompact_convexHull
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi : (v i,w i) ∈ convexHull ℝ (range (fun j => (v j,w j))) :=
    subset_convexHull ℝ _ ⟨i,rfl⟩
  obtain ⟨z,hz,H⟩ := hc.exists_isMaxOn ⟨_,hi⟩ overlap_continuous.continuousOn
  refine ⟨z,hz,le_antisymm ?_ ?_⟩
  · exact le_csSup (hc.image overlap_continuous).bddAbove ⟨z,hz,rfl⟩
  · exact csSup_le ⟨overlap z,z,hz,rfl⟩ (by rintro _ ⟨y,hy,rfl⟩; exact H hy)

#print axioms overlap_continuous
#print axioms finite_pair_gauge_attains
end
end O34
