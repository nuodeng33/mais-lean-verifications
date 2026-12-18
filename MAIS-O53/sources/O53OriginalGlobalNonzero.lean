import O53OriginalGlobalFlow

open Set Metric Filter
open scoped BigOperators Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Group G] {m : ℕ}

theorem original_flat_velocity_zero :
    flatOriginalVelocity (0 : FlatState m G) = 0 := by
  ext ⟨i,j⟩
  have zp : packedNeuron (flatNeuron (0 : FlatState m G)) i = 0 := by
    ext k
    rw [flat_pack_coord]
    rfl
  change originalVelocity (flatNeuron (0 : FlatState m G)) i j = 0
  simp [originalVelocity,packedResidualVector,zp,packedMarginGradient,packedX,packedY]

/-- A global original solution of the actual finite-dimensional equation.
The extension to negative times near zero is only to give the original
analysis an ordinary derivative there, rather than a right derivative. -/
theorem original_flat_global_flow_at (x : FlatState m G) (hG : 1 < Fintype.card G) :
    ∃ z : ℝ → FlatState m G, z 0 = x ∧
      ∀ t ≥ 0, HasDerivAt z (flatOriginalVelocity (z t)) t := by
  choose f h0 hd using fun n : ℕ => flat_window x n (by positivity) hG
  have agree (n j : ℕ) (y : ℝ) (hy : y ∈ Icc 0 (n:ℝ)) (hy' : y ∈ Icc 0 (j:ℝ)) :
      f n y = f j y := by
    have h : y ∈ Icc 0 (min (n:ℝ) (j:ℝ)) := ⟨hy.1,le_min hy.2 hy'.2⟩
    refine flat_window_unique (f n) (f j) 0 _ ?_ ?_ (Or.inl ((h0 n).trans (h0 j).symm)) h
    · exact fun u hu => hd n u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
    · exact fun u hu => hd j u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩
  let z := fun t : ℝ => if t < 0 then f 1 t else f (⌈t⌉₊+1) t
  refine ⟨z,by simp [z,h0],fun t ht => ?_⟩
  have normal (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hn : u ≤ (n:ℝ)) :
      z u = f n u := by
    simp only [z,not_lt.mpr hu,ite_false]
    apply agree _ _ _ _ ⟨hu,hn⟩
    refine ⟨hu,?_⟩
    push_cast
    linarith [Nat.le_ceil u]
  by_cases t0 : t = 0
  · subst t
    have near : z =ᶠ[𝓝 (0:ℝ)] f 1 := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with u hu
      by_cases neg : u < 0
      · simp [z,neg]
      · exact normal 1 u (le_of_not_gt neg) (by simpa using hu.le)
    have D := hd 1 0 (by simp)
    have y := near.eq_of_nhds
    exact (D.congr_of_eventuallyEq near).congr_deriv (congrArg _ y.symm)
  · let n := ⌈t⌉₊+1
    have tn : t < (n:ℝ) := by
      dsimp [n]; push_cast
      linarith [Nat.le_ceil t]
    have near : z =ᶠ[𝓝 t] f n := by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht (Ne.symm t0)) tn] with u hu
      exact normal n u hu.1.le hu.2.le
    have D := hd n t ⟨ht,tn.le⟩
    exact (D.congr_of_eventuallyEq near).congr_deriv (congrArg _ near.eq_of_nhds.symm)

theorem original_flat_flow_ne_zero (z : ℝ → FlatState m G)
    (D : ∀ t ≥ 0, HasDerivAt z (flatOriginalVelocity (z t)) t)
    (z0 : z 0 ≠ 0) (t : ℝ) (ht : 0 ≤ t) : z t ≠ 0 := by
  intro bad
  have h := flat_window_unique z (fun _ => 0) 0 t
    (fun s hs => D s hs.1)
    (fun s _ => by simpa only [original_flat_velocity_zero] using
      (hasDerivAt_const (x := s) (0 : FlatState m G)))
    (Or.inr bad)
  exact z0 (h ⟨le_rfl,ht⟩)

omit [DecidableEq G] [Group G] in
theorem original_flow_radius_pos_of_flat_ne_zero (z : FlatState m G) (hz : z ≠ 0) :
    0 < originalRadius (flatNeuron z) := by
  unfold originalRadius
  rw [← flat_norm_is_original]
  exact Real.sqrt_pos.2 (pow_pos (norm_pos_iff.mpr hz) 2)

#print axioms original_flat_global_flow_at
#print axioms original_flat_flow_ne_zero
#print axioms original_flow_radius_pos_of_flat_ne_zero
end
end MAIS.O53
