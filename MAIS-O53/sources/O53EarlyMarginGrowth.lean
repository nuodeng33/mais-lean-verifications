import O53EarlyGramAllWidths
import O53OriginalTailSlice
open Set MeasureTheory
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}

/-- Converts the original early speed bound into growth of the true soft margin,
without changing time variables or choosing a surrogate loss. -/
theorem original_early_margin_growth
    (θ : ℝ → Fin m → Neuron G) (a b k : ℝ) (hab : a ≤ b) (hk : 0 ≤ k)
    (hf : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (originalVelocity (θ t) i) t)
    (hv : ∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc a b))
    (lp : ∀ t ∈ Icc a b, 0 < loss (θ t))
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc a b))
    (gram : ∀ t ∈ Icc a b, k * (fullResidual (θ t))^2 ≤ originalSpeedSq (θ t)) :
    k * (∫ t in a..b, fullResidual (θ t)) ≤
      exactSoftMargin (θ b) - exactSoftMargin (θ a) := by
  let N : ℝ := (Fintype.card G : ℝ)^2
  let S := fun t => originalSpeedSq (θ t)
  let C := fun t => (1-Real.exp (-(N*loss (θ t))))/N
  have hn : 0 < N := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_pos c _
  have Ld t (ht : t ∈ Icc a b) :=
    original_loss_dissipation θ t (hf t ht)
  have cp (t : ℝ) (ht : t ∈ Icc a b) : 0 < C t := by
    apply div_pos _ hn
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hn (lp t ht))))
  have cP (t : ℝ) : C t ≤ fullResidual (θ t) := by
    apply (div_le_iff₀ hn).mpr
    rw [mul_comm (fullResidual (θ t))]
    simpa only [totalTableLogLoss_eq,N] using exact_residual_soft_margin_factor (θ t)
  have gd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => exactSoftMargin (θ s)) (S t / C t) t := by
    have nn : 0 ≤ S t := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have L' : HasDerivAt (fun s => loss (θ s)) (-(Real.sqrt (S t)^2)) t := by
      simpa only [Real.sq_sqrt nn,S] using Ld t ht
    simpa only [exactSoftMargin,totalTableLogLoss_eq,C,N,Real.sq_sqrt nn] using
      soft_margin_deriv_of_exact_loss (fun s => loss (θ s)) N (Real.sqrt (S t)) t hn (lp t ht) L'
  have lc : ContinuousOn (fun t => loss (θ t)) (Icc a b) :=
    fun t ht => (Ld t ht).continuousAt.continuousWithinAt
  have cc : ContinuousOn C (Icc a b) :=
    (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := N)).mul lc).neg)).div_const _
  have sc : ContinuousOn S (Icc a b) := by
    unfold S originalSpeedSq
    exact continuousOn_finsetSum _ (fun i _ => (hv i).norm.pow 2)
  have I := (sc.div cc (fun t ht => (cp t ht).ne')).intervalIntegrable_of_Icc
    (μ := volume) hab
  have F : (∫ t in a..b, S t / C t) = exactSoftMargin (θ b) - exactSoftMargin (θ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => exactSoftMargin (θ t)) (by simpa only [uIcc_of_le hab] using gd) I
  rw [← F,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((Pp.intervalIntegrable_of_Icc (μ := volume) hab).const_mul k) I (fun t ht => ?_)
  apply (le_div_iff₀ (cp t ht)).mpr
  have hP := (cp t ht).le.trans (cP t)
  have M := mul_le_mul_of_nonneg_left (cP t) (mul_nonneg hk hP)
  exact (by simpa only [mul_assoc, pow_two] using M : k * fullResidual (θ t) * C t ≤
      k * (fullResidual (θ t))^2).trans (gram t ht)

#print axioms original_early_margin_growth
end
end MAIS.O53
