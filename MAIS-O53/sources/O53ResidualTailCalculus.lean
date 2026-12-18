import O53SoftMarginBarrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set MeasureTheory
namespace MAIS.O53
noncomputable section

theorem tail_normalized_margin_monotone
    (r g A J P C : ℝ → ℝ) (a b : ℝ)
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (3*A t/r t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (J t^2/C t) t)
    (rp : ∀ t ∈ Icc a b, 0 < r t) (gp : ∀ t ∈ Icc a b, 0 ≤ g t)
    (cp : ∀ t ∈ Icc a b, 0 < C t)
    (cP : ∀ t ∈ Icc a b, C t ≤ P t)
    (am : ∀ t ∈ Icc a b, g t * P t ≤ A t)
    (jc : ∀ t ∈ Icc a b, 3*A t/r t ≤ J t) :
    MonotoneOn (fun t => g t / r t^3) (Icc a b) := by
  let f := fun t => g t/r t^3
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f
      ((J t^2/C t * r t^3 - g t * (3*r t^2*(3*A t/r t))) / (r t^3)^2) t := by
    have v := (hg t ht).div ((hr t ht).pow 3) (pow_ne_zero _ (rp t ht).ne')
    change HasDerivAt (g / r ^ 3) _ t
    simpa only [Nat.cast_ofNat,show 3-1=2 by decide,Pi.pow_apply] using v
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  have ht' := interior_subset ht
  rw [(hd t ht').deriv]
  have pp := (cp t ht').trans_le (cP t ht')
  have an : 0 ≤ A t := (mul_nonneg (gp t ht') pp.le).trans (am t ht')
  have rn := rp t ht'
  have cj := jc t ht'
  have e : 9*A t^2 ≤ J t^2 * r t^2 := by
    have zz := (div_le_iff₀ rn).mp cj
    have sq := (sq_le_sq₀ (by positivity : 0 ≤ 3*A t)
      (by linarith : 0 ≤ J t*r t)).mpr zz
    norm_num [mul_pow] at sq ⊢
    exact sq
  have ag : g t*C t ≤ A t :=
    (mul_le_mul_of_nonneg_left (cP t ht') (gp t ht')).trans (am t ht')
  have hnum : 9*g t*A t*C t ≤ J t^2*r t^2 := by
    have h₁ := mul_le_mul_of_nonneg_right ag (show 0 ≤ 9*A t by positivity)
    nlinarith only [h₁,e]
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  have q : g t * (3 * r t ^ 2 * (3 * A t / r t)) = 9*g t*A t*r t := by
    field_simp [rn.ne']
    <;> ring
  rw [q,div_mul_eq_mul_div]
  apply (le_div_iff₀ (cp t ht')).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hnum rn.le]

theorem finite_residual_tail_bound
    (r g A J P C : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (3*A t/r t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (J t^2/C t) t)
    (rp : ∀ t ∈ Icc a b, 0 < r t) (gp : ∀ t ∈ Icc a b, 0 ≤ g t)
    (cp : ∀ t ∈ Icc a b, 0 < C t) (cP : ∀ t ∈ Icc a b, C t ≤ P t)
    (am : ∀ t ∈ Icc a b, g t * P t ≤ A t)
    (jc : ∀ t ∈ Icc a b, 3*A t/r t ≤ J t)
    (Ap : ContinuousOn A (Icc a b)) (Pp : ContinuousOn P (Icc a b))
    (start : 0 < g a) :
    (∫ t in a..b, P t) ≤ (r a)^2/(3*g a) := by
  let γ := g a / r a^3
  have ar : 0 < r a := rp a ⟨le_rfl,hab⟩
  have γp : 0 < γ := div_pos start (pow_pos ar _)
  have mon := tail_normalized_margin_monotone r g A J P C a b hr hg rp gp cp cP am jc
  let v := fun t => -(3*A t/r t) / r t^2
  have ri : ContinuousOn r (Icc a b) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have vc : ContinuousOn v (Icc a b) := by
    exact (((continuousOn_const.mul Ap).div ri (fun t ht => (rp t ht).ne')).neg).div
      (ri.pow 2) (fun t ht => pow_ne_zero _ (rp t ht).ne')
  have iv := vc.intervalIntegrable_of_Icc (μ := volume) hab
  have ip := Pp.intervalIntegrable_of_Icc (μ := volume) hab
  have hi : (∫ t in a..b, v t) = (r b)⁻¹ - (r a)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using fun t ht => (hr t ht).inv (rp t ht).ne') iv
  have cmp (t : ℝ) (ht : t ∈ Icc a b) : (3*γ)*P t ≤ -v t := by
    have R := rp t ht
    have Z := (le_div_iff₀ (pow_pos R 3)).mp (mon ⟨le_rfl,hab⟩ ht ht.1)
    have Z' := (mul_le_mul_of_nonneg_right Z ((cp t ht).le.trans (cP t ht))).trans (am t ht)
    simp only [v,neg_div,neg_neg]
    apply (le_div_iff₀ (pow_pos R 2)).mpr
    apply (le_div_iff₀ R).mpr
    nlinarith only [Z']
  have inte := intervalIntegral.integral_mono_on hab (ip.const_mul (3*γ)) iv.neg cmp
  rw [intervalIntegral.integral_const_mul] at inte
  change 3*γ*(∫ t in a..b, P t) ≤ (∫ t in a..b, -v t) at inte
  rw [intervalIntegral.integral_neg,hi] at inte
  have hupper : (3*γ)*(∫ t in a..b, P t) ≤ (r a)⁻¹ := by
    linarith [inv_nonneg.mpr (rp b ⟨hab,le_rfl⟩).le]
  apply (le_div_iff₀ (by positivity : 0 < 3*g a)).mpr
  have z := mul_le_mul_of_nonneg_right hupper (pow_pos ar 3).le
  dsimp only [γ] at z
  field_simp [ar.ne'] at z
  nlinarith only [z]

#print axioms tail_normalized_margin_monotone
#print axioms finite_residual_tail_bound
end
end MAIS.O53
