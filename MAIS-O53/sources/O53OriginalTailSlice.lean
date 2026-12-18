import O53ResidualTailCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open scoped BigOperators
open Set MeasureTheory
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

def exactSignedMarginMass (θ : Fin m → Neuron G) : ℝ :=
  (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
    scoreProb θ a b c * (logit θ a b (a*b) - logit θ a b c))/(Fintype.card G : ℝ)^2

theorem soft_margin_mass_lower (θ : Fin m → Neuron G) :
    exactSoftMargin θ * fullResidual θ ≤ exactSignedMarginMass θ := by
  rw [← fullResidual_wrong_sum,exactSignedMarginMass,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c hc => ?_)))
  rw [mul_comm (exactSoftMargin θ)]
  exact mul_le_mul_of_nonneg_left (exact_soft_margin_le_each θ a b c (Finset.mem_erase.mp hc).1)
    (scoreProb_positive θ a b c).le

/-- The exact cross-entropy clock conversion; no exponential-loss surrogate. -/
theorem soft_margin_deriv_of_exact_loss
    (L : ℝ → ℝ) (N J t : ℝ) (hn : 0 < N) (hp : 0 < L t)
    (hL : HasDerivAt L (-(J^2)) t) :
    HasDerivAt (fun s => -Real.log (Real.exp (N*L s)-1))
      (J^2/((1-Real.exp (-(N*L t)))/N)) t := by
  let z := Real.exp (N*L t)
  have hz : 1 < z := Real.one_lt_exp_iff.2 (mul_pos hn hp)
  have he := (((hL.const_mul N).exp.sub_const 1).log (sub_ne_zero.mpr hz.ne')).neg
  have e : 1-z⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    have h := inv_lt_one_of_one_lt₀ hz
    exact h.ne'
  convert he using 1
  rw [Real.exp_neg]
  change J^2/((1-z⁻¹)/N) = -(z * (N * -(J^2)) / (z-1))
  field_simp [hn.ne', hz.ne', (show z ≠ 0 by positivity), e]
  <;> ring

/-- Actual O53 loss and probability plugged into the tail estimate. The scalar
radius derivative, loss dissipation, and Cauchy bound are explicit hypotheses
to be verified on the original joint gradient-flow trajectory. -/
theorem original_residual_interval_after_positive_margin [Nonempty G]
    (θ : ℝ → Fin m → Neuron G) (r J : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (3*exactSignedMarginMass (θ t)/r t) t)
    (hL : ∀ t ∈ Icc a b, HasDerivAt (fun x => loss (θ x)) (-(J t^2)) t)
    (rp : ∀ t ∈ Icc a b, 0 < r t)
    (lp : ∀ t ∈ Icc a b, 0 < loss (θ t))
    (gp : ∀ t ∈ Icc a b, 0 ≤ exactSoftMargin (θ t))
    (jc : ∀ t ∈ Icc a b, 3*exactSignedMarginMass (θ t)/r t ≤ J t)
    (Ap : ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc a b))
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc a b))
    (start : 0 < exactSoftMargin (θ a)) :
    (∫ t in a..b, fullResidual (θ t)) ≤ (r a)^2/(3*exactSoftMargin (θ a)) := by
  let N : ℝ := (Fintype.card G : ℝ)^2
  let C := fun t => (1-Real.exp (-(N*loss (θ t))))/N
  have hn : 0 < N := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_pos c _
  have gd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => exactSoftMargin (θ s)) (J t^2/C t) t := by
    simpa only [exactSoftMargin,totalTableLogLoss_eq,C,N] using
      soft_margin_deriv_of_exact_loss (fun s => loss (θ s)) N (J t) t hn (lp t ht) (hL t ht)
  have cp (t : ℝ) (ht : t ∈ Icc a b) : 0 < C t := by
    apply div_pos _ hn
    have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hn (lp t ht)))
    linarith
  have cP (t : ℝ) : C t ≤ fullResidual (θ t) := by
    apply (div_le_iff₀ hn).mpr
    rw [mul_comm (fullResidual (θ t))]
    simpa only [totalTableLogLoss_eq,N] using exact_residual_soft_margin_factor (θ t)
  exact finite_residual_tail_bound r _ _ J _ C a b hab hr gd rp gp cp (fun t _ => cP t)
    (fun t _ => soft_margin_mass_lower (θ t)) jc Ap Pp start

#print axioms original_residual_interval_after_positive_margin
#print axioms soft_margin_mass_lower
#print axioms soft_margin_deriv_of_exact_loss
end
end MAIS.O53
