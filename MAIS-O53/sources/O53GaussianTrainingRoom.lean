import O53ActualOrbitCentered

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {G : Type*} [Group G] [Fintype G]

private theorem scaleTriple_smul (c : ℝ) (p : RawTriple G) : scaleTriple c p = c • p := by
  rfl

private theorem continuous_physical_embedding : Continuous (embedRawTriple (G:=G)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × G => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases a : i.1 = 0
  · simpa only [a,if_true,Function.comp_def] using (continuous_apply i.2).comp continuous_fst
  · by_cases b : i.1 = 1
    · simpa only [a,b,if_true,if_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_fst.comp continuous_snd)
    · simpa only [a,b,if_true,if_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_snd.comp continuous_snd)

private theorem embed_scale (c : ℝ) (p : RawTriple G) :
    embedRawTriple (c • p) = c • embedRawTriple p := by
  ext i
  rcases i with ⟨i,j⟩
  fin_cases i <;> rfl

private theorem scaled_distance (a : ℝ) (x y : RawTriple G) :
    dist (a • x) (a • y) = |a| * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]

/-- A bounded quadratic displacement stays in the original open cone
when represented in the true joint physical norm. -/
theorem quadratic_motion_stays_in_room (U : Set (RawTriple G))
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (u w y : RawTriple G) (a r : ℝ) (ha : 0 < a)
    (within : Metric.ball u r ⊆ U) (wdist : dist w u < r/2)
    (cap : ‖embedRawTriple y - embedRawTriple (a • w)‖ ≤ a*(r/2)) :
    y ∈ U := by
  have mid : dist (a • w) (a • u) < a*(r/2) := by
    rw [scaled_distance,abs_of_pos ha]
    exact mul_lt_mul_of_pos_left wdist ha
  have yd : dist y (a • u) < a*r := by
    apply lt_of_le_of_lt (dist_triangle _ (a • w) _)
    have hd := (raw_sup_distance_is_at_most_joint_physical_distance y (a • w)).trans cap
    linarith
  have yr : dist (a⁻¹ • y) u < r := by
    have tu : a⁻¹ • (a • u) = u := by rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    rw [← tu,scaled_distance,abs_of_pos (inv_pos.mpr ha)]
    have hh := mul_lt_mul_of_pos_left yd (inv_pos.mpr ha)
    rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hh
  have vmem : a⁻¹ • y ∈ U := within yr
  have fin := hom vmem a ha
  rwa [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] at fin

#print axioms quadratic_motion_stays_in_room
end MAIS.O53
