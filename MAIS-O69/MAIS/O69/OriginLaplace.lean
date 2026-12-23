import MAIS.O69.LineAndTailLaplace
import MAIS.O69.WindowAndRegimes
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# MAIS-O69 (`MAIS-A6 Problem 6.1`): 2D Isolated-Origin Laplace Asymptotics & Full `EstimatorAsymptotics` Proof

## Contents
Completes the end-to-end 2D compact-domain Laplace analysis on `Theta = {w ∈ ℝ² : w₁² + w₂² ≤ 9}`
for the actual empirical posterior expectation estimator `estEmp t γ ybar = N_emp / Z_emp`:
1. **Exact 2D Polar Integrals**:
   - `integral_2d_originZ`: `∫ p : ℝ × ℝ, exp (-(p.1² + p.2²)⁴ / 2) = π * 2^(-7/4) * Γ(1/4)`.
   - `integral_2d_originN`: `∫ p : ℝ × ℝ, ((p.1² + p.2²)⁴ / 2) * exp (-(p.1² + p.2²)⁴ / 2) = (1/4) * π * 2^(-7/4) * Γ(1/4)`.
2. **Logarithmic Regime (`γ_n ≤ C log t_n`)**:
   - `originChart_Z_asymp_log`: `exp(γ_n / 2) * t_n^(1/4) * Z_emp (t_n) (γ_n) (ybar_n) U_O → π * 2^(-7/4) * Γ(1/4)`.
   - `originChart_N_asymp_log`: `exp(γ_n / 2) * t_n^(1/4) * N_emp (t_n) (γ_n) (ybar_n) U_O → (1/4) * π * 2^(-7/4) * Γ(1/4)`.
3. **Uniform-Suppression (`γ/log t → ∞, γ/t → 0`), Comparable (`γ/t → c`), and Over-Localized (`γ/t → ∞`) Regimes**:
   - `originChart_uniform_suppression_negligible`
   - `originChart_linear_gamma_negligible`
4. **End-to-End Assembly**:
   - `estEmp_satisfies_EstimatorAsymptotics`: proves `EstimatorAsymptotics t γ (fun n => estEmp (t n) (γ n) (ybar n))`
     unconditionally for all `t_n → ∞`, `γ_n → ∞`, `√(t_n) * ybar_n → 0`.
-/

namespace MAIS.O69

open Real MeasureTheory Set Filter Topology

noncomputable section

/-! ### 1. Exact 2D Radial Model Integrals & Integrability Helpers -/

private lemma le_pow_four_add_one {s : ℝ} (hs : 0 ≤ s) : s ≤ s ^ 4 + 1 := by
  by_cases h1 : s ≤ 1
  · nlinarith [sq_nonneg (s ^ 2)]
  · have h1' : 1 < s := lt_of_not_ge h1
    have h2 : s ≤ s ^ 2 := by nlinarith
    have h4 : s ^ 2 ≤ s ^ 4 := by nlinarith
    linarith

private lemma mul_exp_neg_le_inv {c u : ℝ} (hc : 0 < c) (_hu : 0 ≤ u) :
    u * exp (-c * u) ≤ 1 / c := by
  have h1 : c * u ≤ exp (c * u) := by linarith [add_one_le_exp (c * u)]
  have h2 : exp (-c * u) = (exp (c * u))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [h2]
  have hpos : 0 < exp (c * u) := exp_pos _
  have h3 : c * u * (exp (c * u))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hpos, one_mul]; exact h1
  exact (le_div_iff₀' hc).mpr (by linarith)

private lemma integrable_exp_neg_r8 {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ => exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) volume := by
  have hdom : Integrable (fun p : ℝ × ℝ => exp c * exp (-c * p.1 ^ 2 - c * p.2 ^ 2)) volume :=
    (integrable_exp_neg_quad hc hc).const_mul (exp c)
  refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow 4))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    have hs := le_pow_four_add_one (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)
    exact exp_le_exp.mpr (by nlinarith)

private lemma integrable_r8_mul_exp_neg_r8 {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ 4 * exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) volume := by
  have hdom : Integrable (fun p : ℝ × ℝ => (2 / c) * exp (-(c / 2) * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) volume :=
    (integrable_exp_neg_r8 (by positivity : 0 < c / 2)).const_mul (2 / c)
  refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow 4).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow 4)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set u := (p.1 ^ 2 + p.2 ^ 2) ^ 4
    have hu : 0 ≤ u := by positivity
    have hsplit : exp (-c * u) = exp (-(c / 2) * u) * exp (-(c / 2) * u) := by
      rw [← exp_add]; congr 1; ring
    have hmul := mul_exp_neg_le_inv (by positivity : 0 < c / 2) hu
    have hinv : 1 / (c / 2) = 2 / c := by field_simp [hc.ne']
    rw [hinv] at hmul
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul (exp_pos _).le

private lemma integrable_r4_mul_exp_neg_r8 {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ 2 * exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) volume := by
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (p.1 ^ 2 + p.2 ^ 2) ^ 4 * exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4) +
      exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) volume :=
    (integrable_r8_mul_exp_neg_r8 hc).add (integrable_exp_neg_r8 hc)
  refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow 2).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow 4)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : (p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) ^ 4 + 1 := by
      nlinarith [sq_nonneg ((p.1 ^ 2 + p.2 ^ 2) ^ 2 - 1)]
    have hexp : 0 ≤ exp (-c * (p.1 ^ 2 + p.2 ^ 2) ^ 4) := (exp_pos _).le
    nlinarith

/-- Polar-coordinate reduction for any radial function on `ℝ × ℝ`. -/
private lemma integral_radial_2d (g : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) = 2 * π * ∫ r in Ioi (0 : ℝ), r * g (r ^ 2) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => g (p.1 ^ 2 + p.2 ^ 2))]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * g (p.1 ^ 2)) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc
        (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2
          = p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    rw [hsq, smul_eq_mul, mul_one]
  rw [hcongr]
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun r : ℝ => r * g (r ^ 2)) (g := fun _ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-π) π)
  rw [Measure.volume_eq_prod, hprod]
  have hθ : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
    ring
  rw [hθ, mul_comm]

/-- **2D Origin Model Partition Function**:
    `∫ p : ℝ × ℝ, exp (-(p.1² + p.2²)⁴ / 2) = π * 2^(-7/4) * Γ(1/4)`. -/
theorem integral_2d_originZ :
    ∫ p : ℝ × ℝ, exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2) =
      π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) := by
  have hrad := integral_radial_2d (fun s => exp (-s ^ 4 / 2))
  have h1 : (∫ p : ℝ × ℝ, exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2)) =
      2 * π * ∫ r in Ioi (0 : ℝ), r * exp (-(1 / 2 : ℝ) * r ^ 8) := by
    rw [hrad]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    congr 2; ring
  rw [h1]
  have hmod := originModelZ_eq (t := 1) (γ := 0) (by norm_num)
  unfold originModelZ at hmod
  simp only [neg_zero, zero_div, exp_zero, one_mul, one_rpow, mul_one] at hmod
  exact hmod

/-- **2D Origin Model Numerator**:
    `∫ p : ℝ × ℝ, ((p.1² + p.2²)⁴ / 2) * exp (-(p.1² + p.2²)⁴ / 2) = (1/4) * π * 2^(-7/4) * Γ(1/4)`. -/
theorem integral_2d_originN :
    ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) ^ 4 / 2) * exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2) =
      (1 / 4 : ℝ) * (π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4)) := by
  have hrad := integral_radial_2d (fun s => (s ^ 4 / 2) * exp (-s ^ 4 / 2))
  have h1 : (∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) ^ 4 / 2) * exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2)) =
      2 * π * ∫ r in Ioi (0 : ℝ), ((1 / 2 : ℝ) * r ^ 8) * r * exp (-(1 / 2 : ℝ) * r ^ 8) := by
    rw [hrad]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    have hpow : (r ^ 2) ^ 4 = r ^ 8 := by ring
    rw [hpow]
    have hexp : -(r ^ 8) / 2 = -(1 / 2 : ℝ) * r ^ 8 := by ring
    rw [hexp]; ring
  rw [h1]
  have hN := originModelN_eq (t := 1) (γ := 0) (by norm_num)
  have hZ := originModelZ_eq (t := 1) (γ := 0) (by norm_num)
  unfold originModelN at hN
  simp only [neg_zero, zero_div, exp_zero, one_mul, one_rpow, mul_one] at hN hZ
  rw [hN, hZ]

/-! ### 2. Origin Chart Rescaling & Uniform DCT in the Logarithmic Regime (`γ ≤ C log t`) -/

private lemma gamma_mul_r_le_r8 {t γ r : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hr : 0 ≤ r) :
    γ * r ≤ (t / 32) * r ^ 8 + (32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((8 : ℝ) / 7) * t ^ (-(1 : ℝ) / 7) := by
  by_cases hcase : r ^ 7 ≤ 32 * γ / t
  · have hr_le : r ≤ (32 * γ / t) ^ ((1 : ℝ) / 7) := by
      have h1 : (r ^ 7) ^ ((1 : ℝ) / 7) ≤ (32 * γ / t) ^ ((1 : ℝ) / 7) :=
        rpow_le_rpow (by positivity) hcase (by norm_num)
      have h2 : (r ^ 7) ^ ((1 : ℝ) / 7) = r := by
        rw [← rpow_natCast, ← rpow_mul hr]; norm_num
      rwa [h2] at h1
    have hterm : γ * (32 * γ / t) ^ ((1 : ℝ) / 7) =
        (32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((8 : ℝ) / 7) * t ^ (-(1 : ℝ) / 7) := by
      rw [div_rpow (by positivity) ht.le, mul_rpow (by norm_num) hγ.le, div_eq_mul_inv,
        ← rpow_neg ht.le]
      have hγpow : γ * γ ^ ((1 : ℝ) / 7) = γ ^ ((8 : ℝ) / 7) := by
        nth_rw 1 [← rpow_one γ]
        rw [← rpow_add hγ]; norm_num
      calc
        γ * ((32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((1 : ℝ) / 7) * t ^ (-((1 : ℝ) / 7)))
          = (32 : ℝ) ^ ((1 : ℝ) / 7) * (γ * γ ^ ((1 : ℝ) / 7)) * t ^ (-(1 : ℝ) / 7) := by
              rw [neg_div]; ring
        _ = (32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((8 : ℝ) / 7) * t ^ (-(1 : ℝ) / 7) := by rw [hγpow]
    have hmul : γ * r ≤ γ * (32 * γ / t) ^ ((1 : ℝ) / 7) :=
      mul_le_mul_of_nonneg_left hr_le hγ.le
    have hnn : 0 ≤ (t / 32) * r ^ 8 := by positivity
    linarith
  · have hcase' : 32 * γ / t < r ^ 7 := lt_of_not_ge hcase
    have h1 : (t / 32) * (32 * γ / t) ≤ (t / 32) * r ^ 7 :=
      mul_le_mul_of_nonneg_left hcase'.le (by positivity)
    have h2 : (t / 32) * (32 * γ / t) = γ := by field_simp [ht.ne']
    rw [h2] at h1
    have h3 : γ * r ≤ (t / 32) * r ^ 7 * r := mul_le_mul_of_nonneg_right h1 hr
    have h4 : (t / 32) * r ^ 7 * r = (t / 32) * r ^ 8 := by ring
    have hnn : 0 ≤ (32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((8 : ℝ) / 7) * t ^ (-(1 : ℝ) / 7) := by positivity
    linarith

private lemma empV_origin_sub_half_gamma_lower {t γ ybar : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    {w : ℝ × ℝ} (hw : w ∈ U_O) :
    (t / 32) * (w.1 ^ 2 + w.2 ^ 2) ^ 4 - t * ybar ^ 2 -
        (32 : ℝ) ^ ((1 : ℝ) / 7) * γ ^ ((8 : ℝ) / 7) * t ^ (-(1 : ℝ) / 7) ≤
      empV t γ ybar w - γ / 2 := by
  have hfluc := empirical_fluctuation_lower_bound ybar w
  set r := √(w.1 ^ 2 + w.2 ^ 2)
  have hr_nn : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = w.1 ^ 2 + w.2 ^ 2 := sq_sqrt (by positivity)
  have hr8 : r ^ 8 = (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
      _ = (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by rw [hr2]
  have hrad : r ≤ 1 / 2 := by
    calc r ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [show w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 from hw])
      _ = 1 / 2 := sqrt_sq (by norm_num)
  have hK := K_ge_r8_div_8 w hrad
  rw [show √(w.1 ^ 2 + w.2 ^ 2) = r from rfl, hr8] at hK
  have hKpart : (t / 16) * (w.1 ^ 2 + w.2 ^ 2) ^ 4 - t * ybar ^ 2 ≤ t * (K w - ybar * mu w) := by
    nlinarith
  have hw1_le : w.1 ≤ r := by
    calc w.1 ≤ |w.1| := le_abs_self w.1
      _ = √(w.1 ^ 2) := (sqrt_sq_eq_abs w.1).symm
      _ ≤ √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
  have hdist : -2 * r ≤ distSqToStar w - 1 := by
    unfold distSqToStar
    nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  have hγpart : -γ * r ≤ (γ / 2) * (distSqToStar w - 1) := by nlinarith
  have hyoung := gamma_mul_r_le_r8 ht hγ hr_nn
  rw [hr8] at hyoung
  unfold empV
  linarith

private lemma tendsto_log_div_rpow_one_eighth :
    Tendsto (fun x : ℝ => log x / x ^ ((1 : ℝ) / 8)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero

private lemma tendsto_gamma_mul_t_neg_eighth {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n)) :
    Tendsto (fun n => γ n * (t n) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => C * (log (t n) / (t n) ^ ((1 : ℝ) / 8))) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_rpow_one_eighth.comp ht).const_mul C
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [ht.eventually_gt_atTop 1, hγ.eventually_gt_atTop 0, hO] with n htn hγn hOn
  have htpos : 0 < t n := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [neg_div, rpow_neg htpos.le, ← div_eq_mul_inv]
  have h1 : γ n / (t n) ^ ((1 : ℝ) / 8) ≤ (C * log (t n)) / (t n) ^ ((1 : ℝ) / 8) :=
    div_le_div_of_nonneg_right hOn (by positivity)
  rw [mul_div_assoc] at h1
  exact h1

private lemma tendsto_gamma_rpow_87_t_neg_17 {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n)) :
    Tendsto (fun n => (γ n) ^ ((8 : ℝ) / 7) * (t n) ^ (-(1 : ℝ) / 7)) atTop (𝓝 0) := by
  have h1 := tendsto_gamma_mul_t_neg_eighth ht hγ hC hO
  have hpow : Tendsto (fun n => (γ n * (t n) ^ (-(1 : ℝ) / 8)) ^ ((8 : ℝ) / 7)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ ((8 : ℝ) / 7)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 7)).continuousAt
    have hcomp := hc.tendsto.comp h1
    rw [zero_rpow (by norm_num : (8 : ℝ) / 7 ≠ 0)] at hcomp
    exact hcomp
  refine hpow.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
  rw [mul_rpow hγn.le (by positivity), ← rpow_mul htn.le]
  congr 2; norm_num

private lemma isCompact_U_O : IsCompact U_O := by
  have hclosed : IsClosed U_O :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hsub : U_O ⊆ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := fun w hw => by
    have h1 : w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 := hw
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.2]) (by norm_num),
           abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.1]) (by norm_num)⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- 2D rescaling identity on `U_O` with scale `a > 0`:
    `∫ p : ℝ × ℝ, U_O.indicator f (a * p.1, a * p.2) = (a²)⁻¹ * ∫ w in U_O, f w`. -/
private lemma origin_rescaling_integral {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : Integrable (U_O.indicator f) volume) :
    ∫ p : ℝ × ℝ, U_O.indicator f (a * p.1, a * p.2) =
      (a ^ 2)⁻¹ * ∫ w in U_O, f w := by
  have hcomp : Integrable (fun p : ℝ × ℝ => U_O.indicator f (a * p.1, a * p.2)) volume := by
    have heq : (fun p : ℝ × ℝ => U_O.indicator f (a * p.1, a * p.2)) =
        (fun p : ℝ × ℝ => (U_O.indicator f) (a • p)) := by
      ext p; simp [Prod.smul_def, smul_eq_mul]
    rw [heq]
    exact hf.comp_smul ha.ne'
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, U_O.indicator f (a * x, a * y) =
      a⁻¹ * ∫ y : ℝ, U_O.indicator f (a * x, y) := by
    intro x
    rw [Measure.integral_comp_mul_left (fun y => U_O.indicator f (a * x, y)) a,
      abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  simp_rw [hinner, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun x => ∫ y : ℝ, U_O.indicator f (x, y)) a,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    ← Measure.volume_eq_prod, integral_indicator measurableSet_U_O]
  ring

private lemma empV_origin_tendsto_log {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n))
    (p : ℝ × ℝ) :
    Tendsto (fun n => empV (t n) (γ n) (ybar n) ((t n) ^ (-(1 : ℝ) / 8) * p.1, (t n) ^ (-(1 : ℝ) / 8) * p.2) - γ n / 2)
      atTop (𝓝 ((p.1 ^ 2 + p.2 ^ 2) ^ 4 / 2)) := by
  let a : ℕ → ℝ := fun n => (t n) ^ (-(1 : ℝ) / 8)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp ht
    exact h1.congr (fun n => by dsimp [a]; congr 1; ring)
  have hγa : Tendsto (fun n => γ n * a n) atTop (𝓝 0) :=
    tendsto_gamma_mul_t_neg_eighth ht hγ hC hO
  set s := p.1 ^ 2 + p.2 ^ 2
  have hK : Tendsto (fun n => t n * K (a n * p.1, a n * p.2)) atTop (𝓝 (s ^ 4 / 2)) := by
    have heq : (fun n => t n * K (a n * p.1, a n * p.2)) =ᶠ[atTop]
        (fun n => (s ^ 4 / 2) * (a n * p.1 - 1) ^ 2) := by
      filter_upwards [ht.eventually_gt_atTop 0] with n htn
      unfold K mu
      have ha8 : t n * (a n) ^ 8 = 1 := by
        have : (a n) ^ 8 = (t n) ^ (-(1 : ℝ)) := by
          dsimp [a]; rw [← rpow_natCast, ← rpow_mul htn.le]; norm_num
        rw [this, rpow_neg_one, mul_inv_cancel₀ htn.ne']
      dsimp only
      calc
        t n * (((a n * p.1 - 1) * ((a n * p.1) ^ 2 + (a n * p.2) ^ 2) ^ 2) ^ 2 / 2)
          = (t n * (a n) ^ 8) * ((s ^ 4 / 2) * (a n * p.1 - 1) ^ 2) := by dsimp [s]; ring
        _ = (s ^ 4 / 2) * (a n * p.1 - 1) ^ 2 := by rw [ha8, one_mul]
    refine Tendsto.congr' heq.symm ?_
    have h1 : Tendsto (fun n => (a n * p.1 - 1) ^ 2) atTop (𝓝 ((0 * p.1 - 1) ^ 2)) :=
      ((ha.mul tendsto_const_nhds).sub tendsto_const_nhds).pow 2
    simpa using h1.const_mul (s ^ 4 / 2)
  have hfluc : Tendsto (fun n => t n * ybar n * mu (a n * p.1, a n * p.2)) atTop (𝓝 0) := by
    have heq : (fun n => t n * ybar n * mu (a n * p.1, a n * p.2)) =ᶠ[atTop]
        (fun n => (√(t n) * ybar n) * s ^ 2 * (a n * p.1 - 1)) := by
      filter_upwards [ht.eventually_gt_atTop 0] with n htn
      unfold mu
      have ha4 : t n * (a n) ^ 4 = √(t n) := by
        have : (a n) ^ 4 = (t n) ^ (-(1 : ℝ) / 2) := by
          dsimp [a]; rw [← rpow_natCast, ← rpow_mul htn.le]; norm_num
        rw [this, sqrt_eq_rpow]
        nth_rw 1 [← rpow_one (t n)]
        rw [← rpow_add htn]; norm_num
      dsimp only
      calc
        t n * ybar n * ((a n * p.1 - 1) * ((a n * p.1) ^ 2 + (a n * p.2) ^ 2) ^ 2)
          = (t n * (a n) ^ 4) * ybar n * s ^ 2 * (a n * p.1 - 1) := by dsimp [s]; ring
        _ = (√(t n) * ybar n) * s ^ 2 * (a n * p.1 - 1) := by rw [ha4]
    refine Tendsto.congr' heq.symm ?_
    have h1 : Tendsto (fun n => (√(t n) * ybar n) * s ^ 2 * (a n * p.1 - 1))
        atTop (𝓝 (0 * s ^ 2 * (0 * p.1 - 1))) :=
      (hy.mul tendsto_const_nhds).mul ((ha.mul tendsto_const_nhds).sub tendsto_const_nhds)
    simpa using h1
  have hpen : Tendsto (fun n => (γ n / 2) * (distSqToStar (a n * p.1, a n * p.2) - 1)) atTop (𝓝 0) := by
    have heq : (fun n => (γ n / 2) * (distSqToStar (a n * p.1, a n * p.2) - 1)) =
        (fun n => -(γ n * a n) * p.1 + (1 / 2 : ℝ) * (γ n * a n) * a n * s) := by
      ext n; unfold distSqToStar; dsimp [s]; ring
    rw [heq]
    have h1 : Tendsto (fun n => -(γ n * a n) * p.1) atTop (𝓝 0) := by
      simpa using hγa.neg.mul (tendsto_const_nhds (x := p.1))
    have h2 : Tendsto (fun n => (1 / 2 : ℝ) * (γ n * a n) * a n * s) atTop (𝓝 0) := by
      simpa using ((hγa.const_mul (1 / 2 : ℝ)).mul ha).mul (tendsto_const_nhds (x := s))
    simpa using h1.add h2
  have hcomb : (fun n => empV (t n) (γ n) (ybar n) (a n * p.1, a n * p.2) - γ n / 2) =
      (fun n => t n * K (a n * p.1, a n * p.2) -
        t n * ybar n * mu (a n * p.1, a n * p.2) +
        (γ n / 2) * (distSqToStar (a n * p.1, a n * p.2) - 1)) := by
    ext n; unfold empV; ring
  change Tendsto (fun n => empV (t n) (γ n) (ybar n) (a n * p.1, a n * p.2) - γ n / 2) atTop (𝓝 (s ^ 4 / 2))
  rw [hcomb]
  simpa using (hK.sub hfluc).add hpen

/-- **Origin-Chart Partition Function Asymptotics (Log Regime)**:
    When `t_n → ∞`, `γ_n → ∞`, `√(t_n) ybar_n → 0`, and `γ_n ≤ C log t_n` eventually,
    `exp(γ_n / 2) * t_n^(1/4) * Z_emp (t_n) (γ_n) (ybar_n) U_O → π * 2^(-7/4) * Γ(1/4)`. -/
theorem originChart_Z_asymp_log {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n)) :
    Tendsto (fun n => exp (γ n / 2) * (t n) ^ ((1 : ℝ) / 4) * Z_emp (t n) (γ n) (ybar n) U_O)
      atTop (𝓝 (π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4))) := by
  let a : ℕ → ℝ := fun n => (t n) ^ (-(1 : ℝ) / 8)
  have hy2 : Tendsto (fun n => t n * (ybar n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (√(t n) * ybar n) ^ 2) atTop (𝓝 0) := by simpa using hy.pow 2
    refine hsq.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [mul_pow, sq_sqrt htn.le]
  have hyoung_lim : Tendsto (fun n => (32 : ℝ) ^ ((1 : ℝ) / 7) * (γ n) ^ ((8 : ℝ) / 7) * (t n) ^ (-(1 : ℝ) / 7))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_gamma_rpow_87_t_neg_17 ht hγ hC hO).const_mul ((32 : ℝ) ^ ((1 : ℝ) / 7))
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp ht
    exact h1.congr (fun n => by dsimp [a]; congr 1; ring)
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 ∧
      (32 : ℝ) ^ ((1 : ℝ) / 7) * (γ n) ^ ((8 : ℝ) / 7) * (t n) ^ (-(1 : ℝ) / 7) ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hyoung_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n htn hγn h1 h2
    exact ⟨htn, hγn, h1.le, h2.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let F : ℕ → ℝ × ℝ → ℝ := fun k p =>
    U_O.indicator (fun w => exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)))
      (a (k + N) * p.1, a (k + N) * p.2)
  have hrew : ∀ k, exp (γ (k + N) / 2) * (t (k + N)) ^ ((1 : ℝ) / 4) *
      Z_emp (t (k + N)) (γ (k + N)) (ybar (k + N)) U_O = ∫ p : ℝ × ℝ, F k p := by
    intro k
    obtain ⟨htk, _, _, _⟩ := hN (k + N) (Nat.le_add_left N k)
    have ha : 0 < a (k + N) := rpow_pos_of_pos htk _
    have ha2 : ((a (k + N)) ^ 2)⁻¹ = (t (k + N)) ^ ((1 : ℝ) / 4) := by
      dsimp [a]
      rw [← rpow_natCast, ← rpow_mul htk.le, ← rpow_neg htk.le]
      congr 1; norm_num
    have hint : Integrable (U_O.indicator (fun w => exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)))) volume := by
      rw [integrable_indicator_iff measurableSet_U_O]
      exact (Real.continuous_exp.comp ((continuous_empV _ _ _).sub continuous_const).neg).continuousOn.integrableOn_compact isCompact_U_O
    have hres := origin_rescaling_integral ha hint
    rw [ha2] at hres
    dsimp [F]
    rw [hres]
    unfold Z_emp
    have hconst : ∫ w in U_O, exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)) =
        exp (γ (k + N) / 2) * ∫ w in U_O, exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_U_O (fun w _ => ?_)
      rw [← exp_add]; congr 1; ring
    rw [hconst]; ring
  rw [← tendsto_add_atTop_iff_nat N]
  simp_rw [hrew]
  rw [← integral_2d_originZ]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun p : ℝ × ℝ => exp 2 * exp (-(1 / 32 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) ?_ ?_ ?_ ?_
  · intro k
    have hcont : Continuous (fun w : ℝ × ℝ => exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2))) :=
      Real.continuous_exp.comp ((continuous_empV _ _ _).sub continuous_const).neg
    have hmeas : Measurable (fun p : ℝ × ℝ => (a (k + N) * p.1, a (k + N) * p.2)) :=
      ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)).measurable
    exact ((hcont.measurable.indicator measurableSet_U_O).comp hmeas).aestronglyMeasurable
  · exact (integrable_exp_neg_r8 (by norm_num)).const_mul (exp 2)
  · intro k
    obtain ⟨htk, hγk, hyk, hgk⟩ := hN (k + N) (Nat.le_add_left N k)
    refine ae_of_all _ fun p => ?_
    dsimp [F]
    by_cases hw : (a (k + N) * p.1, a (k + N) * p.2) ∈ U_O
    · rw [Set.indicator_of_mem hw, abs_of_pos (exp_pos _), ← exp_add]
      have hlow := empV_origin_sub_half_gamma_lower (ybar := ybar (k + N)) htk hγk hw
      have ha8 : t (k + N) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 4 = (p.1 ^ 2 + p.2 ^ 2) ^ 4 := by
        have h1 : (a (k + N)) ^ 8 = (t (k + N)) ^ (-(1 : ℝ)) := by
          dsimp [a]; rw [← rpow_natCast, ← rpow_mul htk.le]; norm_num
        have h2 : t (k + N) * (a (k + N)) ^ 8 = 1 := by rw [h1, rpow_neg_one, mul_inv_cancel₀ htk.ne']
        calc
          t (k + N) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 4
            = (t (k + N) * (a (k + N)) ^ 8) * (p.1 ^ 2 + p.2 ^ 2) ^ 4 := by ring
          _ = (p.1 ^ 2 + p.2 ^ 2) ^ 4 := by rw [h2, one_mul]
      have hlow' : (1 / 32 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 4 - 2 ≤
          empV (t (k + N)) (γ (k + N)) (ybar (k + N)) (a (k + N) * p.1, a (k + N) * p.2) - γ (k + N) / 2 := by
        have : (t (k + N) / 32) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 4 =
            (1 / 32 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 4 := by
          rw [← ha8]; ring
        linarith
      exact exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hw, abs_zero]; positivity
  · refine ae_of_all _ fun p => ?_
    have hV := (empV_origin_tendsto_log ht hγ hy hC hO p).comp (tendsto_add_atTop_nat N)
    have hexp : Tendsto (fun k => exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N))
        (a (k + N) * p.1, a (k + N) * p.2) - γ (k + N) / 2)))
        atTop (𝓝 (exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2))) := by
      have h1 := Real.continuous_exp.continuousAt.tendsto.comp hV.neg
      have h2 : exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4 / 2)) = exp (-((p.1 ^ 2 + p.2 ^ 2) ^ 4) / 2) := by
        congr 1; ring
      rwa [h2] at h1
    have hev_in : ∀ᶠ k in atTop, (a (k + N) * p.1, a (k + N) * p.2) ∈ U_O := by
      have hrad : Tendsto (fun k => (a (k + N)) ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) atTop (𝓝 0) := by
        simpa using ((ha_lim.comp (tendsto_add_atTop_nat N)).pow 2).mul
          (tendsto_const_nhds (x := p.1 ^ 2 + p.2 ^ 2))
      filter_upwards [hrad.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hk
      show (a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2 ≤ 1 / 4
      nlinarith
    refine hexp.congr' ?_
    filter_upwards [hev_in] with k hk
    dsimp only [F]
    rw [Set.indicator_of_mem hk]

/-- **Origin-Chart Numerator Asymptotics (Log Regime)**:
    When `t_n → ∞`, `γ_n → ∞`, `√(t_n) ybar_n → 0`, and `γ_n ≤ C log t_n` eventually,
    `exp(γ_n / 2) * t_n^(1/4) * N_emp (t_n) (γ_n) (ybar_n) U_O → (1/4) * π * 2^(-7/4) * Γ(1/4)`. -/
theorem originChart_N_asymp_log {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n)) :
    Tendsto (fun n => exp (γ n / 2) * (t n) ^ ((1 : ℝ) / 4) * N_emp (t n) (γ n) (ybar n) U_O)
      atTop (𝓝 ((1 / 4 : ℝ) * (π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4)))) := by
  let a : ℕ → ℝ := fun n => (t n) ^ (-(1 : ℝ) / 8)
  have hy2 : Tendsto (fun n => t n * (ybar n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (√(t n) * ybar n) ^ 2) atTop (𝓝 0) := by simpa using hy.pow 2
    refine hsq.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [mul_pow, sq_sqrt htn.le]
  have hyoung_lim : Tendsto (fun n => (32 : ℝ) ^ ((1 : ℝ) / 7) * (γ n) ^ ((8 : ℝ) / 7) * (t n) ^ (-(1 : ℝ) / 7))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_gamma_rpow_87_t_neg_17 ht hγ hC hO).const_mul ((32 : ℝ) ^ ((1 : ℝ) / 7))
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp ht
    exact h1.congr (fun n => by dsimp [a]; congr 1; ring)
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 ∧
      |√(t n) * ybar n| ≤ 1 ∧
      (32 : ℝ) ^ ((1 : ℝ) / 7) * (γ n) ^ ((8 : ℝ) / 7) * (t n) ^ (-(1 : ℝ) / 7) ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hy.abs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hyoung_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n htn hγn h1 h1' h2
    exact ⟨htn, hγn, h1.le, h1'.le, h2.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let G : ℕ → ℝ × ℝ → ℝ := fun k p =>
    U_O.indicator (fun w => t (k + N) * (K w - ybar (k + N) * mu w) *
      exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)))
      (a (k + N) * p.1, a (k + N) * p.2)
  have hrew : ∀ k, exp (γ (k + N) / 2) * (t (k + N)) ^ ((1 : ℝ) / 4) *
      N_emp (t (k + N)) (γ (k + N)) (ybar (k + N)) U_O = ∫ p : ℝ × ℝ, G k p := by
    intro k
    obtain ⟨htk, _, _, _, _⟩ := hN (k + N) (Nat.le_add_left N k)
    have ha : 0 < a (k + N) := rpow_pos_of_pos htk _
    have ha2 : ((a (k + N)) ^ 2)⁻¹ = (t (k + N)) ^ ((1 : ℝ) / 4) := by
      dsimp [a]
      rw [← rpow_natCast, ← rpow_mul htk.le, ← rpow_neg htk.le]
      congr 1; norm_num
    have hint : Integrable (U_O.indicator (fun w => t (k + N) * (K w - ybar (k + N) * mu w) *
        exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)))) volume := by
      rw [integrable_indicator_iff measurableSet_U_O]
      exact ((continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
        (Real.continuous_exp.comp ((continuous_empV _ _ _).sub continuous_const).neg)).continuousOn.integrableOn_compact
        isCompact_U_O
    have hres := origin_rescaling_integral ha hint
    rw [ha2] at hres
    dsimp [G]
    rw [hres]
    unfold N_emp
    have hconst : ∫ w in U_O, t (k + N) * (K w - ybar (k + N) * mu w) *
          exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)) =
        exp (γ (k + N) / 2) * ∫ w in U_O, t (k + N) * (K w - ybar (k + N) * mu w) *
          exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_U_O (fun w _ => ?_)
      have hexp : exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2)) =
          exp (γ (k + N) / 2) * exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w) := by
        rw [← exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hconst]; ring
  rw [← tendsto_add_atTop_iff_nat N]
  simp_rw [hrew]
  rw [← integral_2d_originN]
  let bound : ℝ × ℝ → ℝ := fun p =>
    (2 * exp 2) * ((p.1 ^ 2 + p.2 ^ 2) ^ 4 * exp (-(1 / 32 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 4)) +
    (2 * exp 2) * ((p.1 ^ 2 + p.2 ^ 2) ^ 2 * exp (-(1 / 32 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 4))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · intro k
    have hcont : Continuous (fun w : ℝ × ℝ =>
        t (k + N) * (K w - ybar (k + N) * mu w) *
          exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) w - γ (k + N) / 2))) :=
      (continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
        (Real.continuous_exp.comp ((continuous_empV _ _ _).sub continuous_const).neg)
    have hmeas : Measurable (fun p : ℝ × ℝ => (a (k + N) * p.1, a (k + N) * p.2)) :=
      ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)).measurable
    exact ((hcont.measurable.indicator measurableSet_U_O).comp hmeas).aestronglyMeasurable
  · exact ((integrable_r8_mul_exp_neg_r8 (by norm_num)).const_mul _).add
      ((integrable_r4_mul_exp_neg_r8 (by norm_num)).const_mul _)
  · intro k
    obtain ⟨htk, hγk, hyk, hyabs, hgk⟩ := hN (k + N) (Nat.le_add_left N k)
    refine ae_of_all _ fun p => ?_
    set s := p.1 ^ 2 + p.2 ^ 2
    dsimp [G, bound]
    by_cases hw : (a (k + N) * p.1, a (k + N) * p.2) ∈ U_O
    · rw [Set.indicator_of_mem hw, abs_mul, abs_of_pos (exp_pos _)]
      have hlow := empV_origin_sub_half_gamma_lower (ybar := ybar (k + N)) htk hγk hw
      have ha8 : t (k + N) * (a (k + N)) ^ 8 = 1 := by
        have : (a (k + N)) ^ 8 = (t (k + N)) ^ (-(1 : ℝ)) := by
          dsimp [a]; rw [← rpow_natCast, ← rpow_mul htk.le]; norm_num
        rw [this, rpow_neg_one, mul_inv_cancel₀ htk.ne']
      have ha4 : t (k + N) * (a (k + N)) ^ 4 = √(t (k + N)) := by
        have : (a (k + N)) ^ 4 = (t (k + N)) ^ (-(1 : ℝ) / 2) := by
          dsimp [a]; rw [← rpow_natCast, ← rpow_mul htk.le]; norm_num
        rw [this, sqrt_eq_rpow]
        nth_rw 1 [← rpow_one (t (k + N))]
        rw [← rpow_add htk]; norm_num
      have hexp : exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N)) (a (k + N) * p.1, a (k + N) * p.2) - γ (k + N) / 2)) ≤
          exp 2 * exp (-(1 / 32 : ℝ) * s ^ 4) := by
        rw [← exp_add]
        have htr : (t (k + N) / 32) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 4 = (1 / 32 : ℝ) * s ^ 4 := by
          calc
            (t (k + N) / 32) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 4
              = (1 / 32 : ℝ) * (t (k + N) * (a (k + N)) ^ 8) * s ^ 4 := by dsimp [s]; ring
            _ = (1 / 32 : ℝ) * s ^ 4 := by rw [ha8]; ring
        exact exp_le_exp.mpr (by linarith)
      have hw1 : |a (k + N) * p.1| ≤ 1 / 2 := by
        have hsq : (a (k + N) * p.1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have : (a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2 ≤ 1 / 4 := hw
          nlinarith [sq_nonneg (a (k + N) * p.2)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
      have hfac1 : |a (k + N) * p.1 - 1| ≤ 3 / 2 := by
        have h1 := abs_le.mp hw1
        rw [abs_le]; constructor <;> linarith
      have hK_le : |t (k + N) * K (a (k + N) * p.1, a (k + N) * p.2)| ≤ 2 * s ^ 4 := by
        unfold K mu
        dsimp only
        have hrewK : t (k + N) * (((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2) ^ 2 / 2) =
            (s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2 := by
          calc
            t (k + N) * (((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2) ^ 2 / 2)
              = (t (k + N) * (a (k + N)) ^ 8) * ((s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2) := by dsimp [s]; ring
            _ = (s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2 := by rw [ha8, one_mul]
        rw [hrewK, abs_of_nonneg (by positivity)]
        have hsq : (a (k + N) * p.1 - 1) ^ 2 ≤ 4 := by
          have h1 := abs_le.mp hfac1; nlinarith
        nlinarith [show 0 ≤ s ^ 4 by positivity]
      have hmu_le : |t (k + N) * (ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2))| ≤ 2 * s ^ 2 := by
        unfold mu
        dsimp only
        have hrewM : t (k + N) * (ybar (k + N) * ((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2)) =
            (√(t (k + N)) * ybar (k + N)) * s ^ 2 * (a (k + N) * p.1 - 1) := by
          calc
            t (k + N) * (ybar (k + N) * ((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2))
              = (t (k + N) * (a (k + N)) ^ 4) * ybar (k + N) * s ^ 2 * (a (k + N) * p.1 - 1) := by dsimp [s]; ring
            _ = (√(t (k + N)) * ybar (k + N)) * s ^ 2 * (a (k + N) * p.1 - 1) := by rw [ha4]
        rw [hrewM, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2)]
        have hprod : |√(t (k + N)) * ybar (k + N)| * |a (k + N) * p.1 - 1| ≤ 2 := by
          nlinarith [abs_nonneg (√(t (k + N)) * ybar (k + N)), abs_nonneg (a (k + N) * p.1 - 1)]
        have h1 : |√(t (k + N)) * ybar (k + N)| * s ^ 2 * |a (k + N) * p.1 - 1| =
            (|√(t (k + N)) * ybar (k + N)| * |a (k + N) * p.1 - 1|) * s ^ 2 := by ring
        rw [h1]
        nlinarith [show 0 ≤ s ^ 2 by positivity]
      have hpre : |t (k + N) * (K (a (k + N) * p.1, a (k + N) * p.2) - ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2))| ≤
          2 * s ^ 4 + 2 * s ^ 2 := by
        rw [mul_sub]
        calc
          |t (k + N) * K (a (k + N) * p.1, a (k + N) * p.2) - t (k + N) * (ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2))|
            ≤ |t (k + N) * K (a (k + N) * p.1, a (k + N) * p.2)| +
              |t (k + N) * (ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2))| := abs_sub _ _
          _ ≤ 2 * s ^ 4 + 2 * s ^ 2 := add_le_add hK_le hmu_le
      have hmul := mul_le_mul hpre hexp (exp_pos _).le (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hw, abs_zero]; positivity
  · refine ae_of_all _ fun p => ?_
    set s := p.1 ^ 2 + p.2 ^ 2
    have hV := (empV_origin_tendsto_log ht hγ hy hC hO p).comp (tendsto_add_atTop_nat N)
    have hexp : Tendsto (fun k => exp (-(empV (t (k + N)) (γ (k + N)) (ybar (k + N))
        (a (k + N) * p.1, a (k + N) * p.2) - γ (k + N) / 2)))
        atTop (𝓝 (exp (-(s ^ 4) / 2))) := by
      have h1 := Real.continuous_exp.continuousAt.tendsto.comp hV.neg
      have h2 : exp (-(s ^ 4 / 2)) = exp (-(s ^ 4) / 2) := by congr 1; ring
      rwa [h2] at h1
    have hpre : Tendsto (fun k => t (k + N) * (K (a (k + N) * p.1, a (k + N) * p.2) -
        ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2)))
        atTop (𝓝 (s ^ 4 / 2)) := by
      have haN := ha_lim.comp (tendsto_add_atTop_nat N)
      have hyN := hy.comp (tendsto_add_atTop_nat N)
      have heq : (fun k => t (k + N) * (K (a (k + N) * p.1, a (k + N) * p.2) -
          ybar (k + N) * mu (a (k + N) * p.1, a (k + N) * p.2))) =ᶠ[atTop]
          (fun k => (s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2 -
            (√(t (k + N)) * ybar (k + N)) * s ^ 2 * (a (k + N) * p.1 - 1)) := by
        filter_upwards [eventually_ge_atTop 0] with k _
        obtain ⟨htk, _, _, _, _⟩ := hN (k + N) (Nat.le_add_left N k)
        have ha8 : t (k + N) * (a (k + N)) ^ 8 = 1 := by
          have : (a (k + N)) ^ 8 = (t (k + N)) ^ (-(1 : ℝ)) := by
            dsimp [a]; rw [← rpow_natCast, ← rpow_mul htk.le]; norm_num
          rw [this, rpow_neg_one, mul_inv_cancel₀ htk.ne']
        have ha4 : t (k + N) * (a (k + N)) ^ 4 = √(t (k + N)) := by
          have : (a (k + N)) ^ 4 = (t (k + N)) ^ (-(1 : ℝ) / 2) := by
            dsimp [a]; rw [← rpow_natCast, ← rpow_mul htk.le]; norm_num
          rw [this, sqrt_eq_rpow]
          nth_rw 1 [← rpow_one (t (k + N))]
          rw [← rpow_add htk]; norm_num
        unfold K mu
        dsimp only
        calc
          t (k + N) * (((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2) ^ 2 / 2 -
              ybar (k + N) * ((a (k + N) * p.1 - 1) * ((a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2) ^ 2))
            = (t (k + N) * (a (k + N)) ^ 8) * ((s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2) -
              (t (k + N) * (a (k + N)) ^ 4) * ybar (k + N) * s ^ 2 * (a (k + N) * p.1 - 1) := by dsimp [s]; ring
          _ = (s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2 -
              (√(t (k + N)) * ybar (k + N)) * s ^ 2 * (a (k + N) * p.1 - 1) := by rw [ha8, ha4]; ring
      refine Tendsto.congr' heq.symm ?_
      have h1 : Tendsto (fun k => (s ^ 4 / 2) * (a (k + N) * p.1 - 1) ^ 2)
          atTop (𝓝 (s ^ 4 / 2)) := by
        simpa using (((haN.mul (tendsto_const_nhds (x := p.1))).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).const_mul (s ^ 4 / 2)
      have h2 : Tendsto (fun k => (√(t (k + N)) * ybar (k + N)) * s ^ 2 * (a (k + N) * p.1 - 1))
          atTop (𝓝 0) := by
        simpa using (hyN.mul tendsto_const_nhds).mul ((haN.mul tendsto_const_nhds).sub tendsto_const_nhds)
      simpa using h1.sub h2
    have hprod := hpre.mul hexp
    have hev_in : ∀ᶠ k in atTop, (a (k + N) * p.1, a (k + N) * p.2) ∈ U_O := by
      have hrad : Tendsto (fun k => (a (k + N)) ^ 2 * s) atTop (𝓝 0) := by
        simpa using ((ha_lim.comp (tendsto_add_atTop_nat N)).pow 2).mul (tendsto_const_nhds (x := s))
      filter_upwards [hrad.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hk
      show (a (k + N) * p.1) ^ 2 + (a (k + N) * p.2) ^ 2 ≤ 1 / 4
      dsimp [s] at hk; nlinarith
    refine hprod.congr' ?_
    filter_upwards [hev_in] with k hk
    dsimp only [G]
    rw [Set.indicator_of_mem hk]

/-! ### 3. Origin Chart Negligibility in Uniform-Suppression, Comparable, and Over-Localized Regimes -/

private lemma volume_U_O_le : volume U_O ≤ ENNReal.ofReal 36 := by
  have hbox : U_O ⊆ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := fun w hw => by
    have h1 : w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 := hw
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.2]) (by norm_num),
           abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.1]) (by norm_num)⟩
  calc volume U_O ≤ volume (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := measure_mono hbox
    _ = ENNReal.ofReal (3 - -3) * ENNReal.ofReal (3 - -3) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    _ = ENNReal.ofReal 36 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

private lemma volume_U_O_ne_top : volume U_O ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top volume_U_O_le

private lemma volume_U_O_real_le : volume.real U_O ≤ 36 := by
  rw [Measure.real_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top volume_U_O_le
  rwa [ENNReal.toReal_ofReal (by norm_num)] at this

private lemma abs_mu_and_K_le_one_on_U_O {w : ℝ × ℝ} (hw : w ∈ U_O) :
    |mu w| ≤ 1 ∧ K w ≤ 1 := by
  have hr2 : w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 := hw
  have hw1 : |w.1| ≤ 1 / 2 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.2]) (by norm_num))
  have hfac : |w.1 - 1| ≤ 3 / 2 := by
    have := abs_le.mp hw1; rw [abs_le]; constructor <;> linarith
  have hmu : |mu w| ≤ 1 := by
    unfold mu
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 2)]
    have hsq : (w.1 ^ 2 + w.2 ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    nlinarith [abs_nonneg (w.1 - 1)]
  have hK : K w ≤ 1 := by
    unfold K
    have : mu w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hmu]
    linarith
  exact ⟨hmu, hK⟩

/-- **Uniform-Suppression Origin Negligibility**:
    When `γ_n / log t_n → +∞` and `γ_n / t_n → 0`, both `√((t+γ)γ) * Z_emp U_O → 0`
    and `√((t+γ)γ) * N_emp U_O → 0`. -/
theorem originChart_uniform_suppression_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    (hγlog : Tendsto (fun n => γ n / log (t n)) atTop atTop)
    (hγt : Tendsto (fun n => γ n / t n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0) ∧
    Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0) := by
  let t' : ℕ → ℝ := fun n => t n / 2
  have ht' : Tendsto t' atTop atTop := ht.atTop_div_const (by norm_num)
  have hγt' : Tendsto (fun n => γ n / t' n) atTop (𝓝 0) := by
    have : (fun n => γ n / t' n) = (fun n => 2 * (γ n / t n)) := by ext n; dsimp [t']; ring
    rw [this]; simpa using hγt.const_mul 2
  have hγlog' : Tendsto (fun n => γ n / log (t' n)) atTop atTop := by
    have hge : ∀ᶠ n in atTop, γ n / log (t n) ≤ γ n / log (t' n) := by
      filter_upwards [ht.eventually_gt_atTop 4, hγ.eventually_gt_atTop 0] with n htn hγn
      have hlogt' : 0 < log (t' n) := Real.log_pos (by dsimp [t']; linarith)
      have hle : log (t' n) ≤ log (t n) := Real.log_le_log (by dsimp [t']; linarith) (by dsimp [t']; linarith)
      exact div_le_div_of_nonneg_left hγn.le hlogt' hle
    exact tendsto_atTop_mono' atTop hge hγlog
  have hsup1 := uniform_suppression_tendsto_zero ht' hγlog' hγt' (1 : ℝ)
  have hsup2 := uniform_suppression_tendsto_zero ht' hγlog' hγt' (2 : ℝ)
  have hy2 : Tendsto (fun n => t n * (ybar n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (√(t n) * ybar n) ^ 2) atTop (𝓝 0) := by simpa using hy.pow 2
    refine hsq.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [mul_pow, sq_sqrt htn.le]
  have hev : ∀ᶠ n in atTop, 2 ≤ t n ∧ 0 < γ n ∧ γ n ≤ t n / 2 ∧
      t n * (ybar n) ^ 2 ≤ 1 ∧ |ybar n| ≤ 1 := by
    filter_upwards [ht.eventually_ge_atTop 2, hγ.eventually_gt_atTop 0,
      hγt.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hy2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n htn hγn hrat hy2n
    have htpos : 0 < t n := by linarith
    have hγle : γ n ≤ t n / 2 := by
      have := (div_lt_iff₀ htpos).mp hrat; linarith
    have hyabs : |ybar n| ≤ 1 := by
      have hsq : (ybar n) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ybar n)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
    exact ⟨htn, hγn, hγle, hy2n.le, hyabs⟩
  constructor
  · have hlim : Tendsto (fun n => (72 * exp 1) * ((t' n) ^ (1 : ℝ) *
        exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))))) atTop (𝓝 0) := by
      simpa using hsup1.const_mul (72 * exp 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hev] with n ⟨htn, hγn, hγle, hy2n, _⟩
    have htpos : 0 < t n := by linarith
    have ht'pos : 0 < t' n := by dsimp [t']; linarith
    have hsq : √((t n + γ n) * γ n) ≤ t n := by
      calc √((t n + γ n) * γ n) ≤ √(t n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = t n := sqrt_sq htpos.le
    have hbound : ∀ w ∈ U_O, exp (-empV (t n) (γ n) (ybar n) w) ≤
        exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))) := by
      intro w hw
      have hfluc := empirical_fluctuation_lower_bound (ybar n) w
      have hrad : √(w.1 ^ 2 + w.2 ^ 2) ≤ 1 / 2 := by
        calc √(w.1 ^ 2 + w.2 ^ 2) ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [show w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 from hw])
          _ = 1 / 2 := sqrt_sq (by norm_num)
      have hpot := uniform_suppression_potential_bound ht'pos hγn w hrad
      have hemp : γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)) - 1 ≤
          empV (t n) (γ n) (ybar n) w := by
        unfold empV; unfold potV at hpot; dsimp [t'] at hpot ⊢; nlinarith
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have hZnn : 0 ≤ Z_emp (t n) (γ n) (ybar n) U_O :=
      setIntegral_nonneg measurableSet_U_O (fun w _ => (exp_pos _).le)
    have hZle : Z_emp (t n) (γ n) (ybar n) U_O ≤
        36 * (exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)))) := by
      unfold Z_emp
      have hle : ∫ w in U_O, exp (-empV (t n) (γ n) (ybar n) w) ≤
          ∫ _ in U_O, (exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)))) := by
        refine setIntegral_mono_on ?_ (integrableOn_const volume_U_O_ne_top) measurableSet_U_O hbound
        exact (Real.continuous_exp.comp (continuous_empV _ _ _).neg).continuousOn.integrableOn_compact
          isCompact_U_O
      rw [setIntegral_const, smul_eq_mul] at hle
      have hV := volume_U_O_real_le
      nlinarith [mul_pos (exp_pos 1) (exp_pos (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hZnn)]
    have hprod := mul_le_mul hsq hZle hZnn htpos.le
    have hE : 0 ≤ exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))) := (exp_pos _).le
    rw [rpow_one]
    dsimp [t'] at hprod hE ⊢
    nlinarith [exp_pos 1]
  · have hlim : Tendsto (fun n => (288 * exp 1) * ((t' n) ^ (2 : ℝ) *
        exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))))) atTop (𝓝 0) := by
      simpa using hsup2.const_mul (288 * exp 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hev] with n ⟨htn, hγn, hγle, hy2n, hyabs⟩
    have htpos : 0 < t n := by linarith
    have ht'pos : 0 < t' n := by dsimp [t']; linarith
    have hsq : √((t n + γ n) * γ n) ≤ t n := by
      calc √((t n + γ n) * γ n) ≤ √(t n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = t n := sqrt_sq htpos.le
    have hNle : |N_emp (t n) (γ n) (ybar n) U_O| ≤
        72 * t n * (exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)))) := by
      unfold N_emp
      have h1 : ‖∫ w in U_O, t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ ≤
          ∫ w in U_O, ‖t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ :=
        norm_integral_le_integral_norm _
      have h2 : ∫ w in U_O, ‖t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ ≤
          ∫ _ in U_O, (2 * t n * (exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))))) := by
        refine setIntegral_mono_on ?_ (integrableOn_const volume_U_O_ne_top) measurableSet_U_O (fun w hw => ?_)
        · exact ((continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
            (Real.continuous_exp.comp (continuous_empV _ _ _).neg)).norm.continuousOn.integrableOn_compact
            isCompact_U_O
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos htpos, abs_of_pos (exp_pos _)]
          obtain ⟨hmu, hK⟩ := abs_mu_and_K_le_one_on_U_O hw
          have hsub : |K w - ybar n * mu w| ≤ 2 := by
            calc |K w - ybar n * mu w| ≤ |K w| + |ybar n * mu w| := abs_sub _ _
              _ = K w + |ybar n| * |mu w| := by rw [abs_of_nonneg (K_nonneg w), abs_mul]
              _ ≤ 1 + 1 * 1 := add_le_add hK (mul_le_mul hyabs hmu (abs_nonneg _) (by norm_num))
              _ = 2 := by norm_num
          have hfluc := empirical_fluctuation_lower_bound (ybar n) w
          have hrad : √(w.1 ^ 2 + w.2 ^ 2) ≤ 1 / 2 := by
            calc √(w.1 ^ 2 + w.2 ^ 2) ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [show w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 from hw])
              _ = 1 / 2 := sqrt_sq (by norm_num)
          have hpot := uniform_suppression_potential_bound ht'pos hγn w hrad
          have hemp : γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)) - 1 ≤
              empV (t n) (γ n) (ybar n) w := by
            unfold empV; unfold potV at hpot; dsimp [t'] at hpot ⊢; nlinarith
          have hexp : exp (-empV (t n) (γ n) (ybar n) w) ≤
              exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))) := by
            rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
          exact mul_le_mul (by nlinarith) hexp (exp_pos _).le (by positivity)
      rw [setIntegral_const, smul_eq_mul] at h2
      rw [Real.norm_eq_abs] at h1
      have hV := volume_U_O_real_le
      have hpos : 0 ≤ 2 * t n * (exp 1 * exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7)))) := by
        positivity
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have hprod := mul_le_mul hsq hNle (abs_nonneg _) htpos.le
    have hE : 0 ≤ exp (-γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t' n) ^ ((1 : ℝ) / 7))) := (exp_pos _).le
    have ht2 : (t' n) ^ (2 : ℝ) = (t n) ^ 2 / 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; dsimp [t']; ring
    rw [ht2]
    nlinarith [exp_pos 1]

/-- **Comparable & Over-Localized Origin Negligibility**:
    Whenever `γ_n ≥ c_0 * t_n` eventually for some `c_0 > 0`, both
    `√((t+γ)γ) * Z_emp U_O → 0` and `√((t+γ)γ) * N_emp U_O → 0`. -/
theorem originChart_linear_gamma_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlin : ∀ᶠ n in atTop, c₀ * t n ≤ γ n) :
    Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0) ∧
    Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0) := by
  have hy2 : Tendsto (fun n => t n * (ybar n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (√(t n) * ybar n) ^ 2) atTop (𝓝 0) := by simpa using hy.pow 2
    refine hsq.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [mul_pow, sq_sqrt htn.le]
  have hdist_UO : ∀ w ∈ U_O, (1 / 4 : ℝ) ≤ distSqToStar w := by
    intro w hw
    have hw1 : |w.1| ≤ 1 / 2 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w.2, show w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 from hw]) (by norm_num))
    have hle := (abs_le.mp hw1).2
    unfold distSqToStar
    nlinarith [sq_nonneg w.2]
  have hev : ∀ᶠ n in atTop, 1 ≤ t n ∧ 0 < γ n ∧ c₀ * t n ≤ γ n ∧
      t n * (ybar n) ^ 2 ≤ 1 ∧ |ybar n| ≤ 1 := by
    filter_upwards [ht.eventually_ge_atTop 1, hγ.eventually_gt_atTop 0, hlin,
      hy2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n htn hγn hln hy2n
    have hyabs : |ybar n| ≤ 1 := by
      have hsq : (ybar n) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ybar n)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
    exact ⟨htn, hγn, hln, hy2n.le, hyabs⟩
  have hpoly1 : Tendsto (fun n => γ n * exp (-γ n / 8)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Tendsto (fun n => (γ n / 8) * exp (-(γ n / 8))) atTop (𝓝 0) :=
      h0.comp (hγ.atTop_div_const (by norm_num))
    have h8 : Tendsto (fun n => 8 * ((γ n / 8) * exp (-(γ n / 8)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul 8
    refine h8.congr (fun n => ?_)
    have : -(γ n / 8) = -γ n / 8 := by ring
    rw [this]; ring
  have hpoly2 : Tendsto (fun n => (γ n) ^ 2 * exp (-γ n / 8)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => u ^ 2 * exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp : Tendsto (fun n => (γ n / 8) ^ 2 * exp (-(γ n / 8))) atTop (𝓝 0) :=
      h0.comp (hγ.atTop_div_const (by norm_num))
    have h64 : Tendsto (fun n => 64 * ((γ n / 8) ^ 2 * exp (-(γ n / 8)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul 64
    refine h64.congr (fun n => ?_)
    have : -(γ n / 8) = -γ n / 8 := by ring
    rw [this]; ring
  set K₀ := √(1 / c₀ + 1)
  have hK₀ : 0 ≤ K₀ := sqrt_nonneg _
  constructor
  · refine squeeze_zero_norm' ?_ (by simpa using hpoly1.const_mul (36 * exp 1 * K₀))
    filter_upwards [hev] with n ⟨htn, hγn, hln, hy2n, _⟩
    have htpos : 0 < t n := by linarith
    have htle : t n ≤ γ n / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
    have hsq : √((t n + γ n) * γ n) ≤ K₀ * γ n := by
      have h1 : (t n + γ n) * γ n ≤ (1 / c₀ + 1) * (γ n) ^ 2 := by
        have : t n + γ n ≤ (1 / c₀ + 1) * γ n := by
          rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
        nlinarith
      calc √((t n + γ n) * γ n) ≤ √((1 / c₀ + 1) * (γ n) ^ 2) := Real.sqrt_le_sqrt h1
        _ = K₀ * γ n := by rw [sqrt_mul (by positivity), sqrt_sq hγn.le]
    have hZnn : 0 ≤ Z_emp (t n) (γ n) (ybar n) U_O :=
      setIntegral_nonneg measurableSet_U_O (fun w _ => (exp_pos _).le)
    have hZle : Z_emp (t n) (γ n) (ybar n) U_O ≤ 36 * (exp 1 * exp (-γ n / 8)) := by
      unfold Z_emp
      have hle : ∫ w in U_O, exp (-empV (t n) (γ n) (ybar n) w) ≤
          ∫ _ in U_O, (exp 1 * exp (-γ n / 8)) := by
        refine setIntegral_mono_on ?_ (integrableOn_const volume_U_O_ne_top) measurableSet_U_O (fun w hw => ?_)
        · exact (Real.continuous_exp.comp (continuous_empV _ _ _).neg).continuousOn.integrableOn_compact
            isCompact_U_O
        · have hfluc := empirical_fluctuation_lower_bound (ybar n) w
          have hKnn := K_nonneg w
          have hd := hdist_UO w hw
          have hemp : γ n / 8 - 1 ≤ empV (t n) (γ n) (ybar n) w := by
            unfold empV; nlinarith
          rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      rw [setIntegral_const, smul_eq_mul] at hle
      have hV := volume_U_O_real_le
      nlinarith [mul_pos (exp_pos 1) (exp_pos (-γ n / 8))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hZnn)]
    have hprod := mul_le_mul hsq hZle hZnn (by positivity)
    linarith
  · refine squeeze_zero_norm' ?_ (by simpa using hpoly2.const_mul (72 * exp 1 * K₀ / c₀))
    filter_upwards [hev] with n ⟨htn, hγn, hln, hy2n, hyabs⟩
    have htpos : 0 < t n := by linarith
    have htle : t n ≤ γ n / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
    have hsq : √((t n + γ n) * γ n) ≤ K₀ * γ n := by
      have h1 : (t n + γ n) * γ n ≤ (1 / c₀ + 1) * (γ n) ^ 2 := by
        have : t n + γ n ≤ (1 / c₀ + 1) * γ n := by
          rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
        nlinarith
      calc √((t n + γ n) * γ n) ≤ √((1 / c₀ + 1) * (γ n) ^ 2) := Real.sqrt_le_sqrt h1
        _ = K₀ * γ n := by rw [sqrt_mul (by positivity), sqrt_sq hγn.le]
    have hNle : |N_emp (t n) (γ n) (ybar n) U_O| ≤ 72 * t n * (exp 1 * exp (-γ n / 8)) := by
      unfold N_emp
      have h1 : ‖∫ w in U_O, t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ ≤
          ∫ w in U_O, ‖t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ :=
        norm_integral_le_integral_norm _
      have h2 : ∫ w in U_O, ‖t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ ≤
          ∫ _ in U_O, (2 * t n * (exp 1 * exp (-γ n / 8))) := by
        refine setIntegral_mono_on ?_ (integrableOn_const volume_U_O_ne_top) measurableSet_U_O (fun w hw => ?_)
        · exact ((continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
            (Real.continuous_exp.comp (continuous_empV _ _ _).neg)).norm.continuousOn.integrableOn_compact
            isCompact_U_O
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos htpos, abs_of_pos (exp_pos _)]
          obtain ⟨hmu, hK⟩ := abs_mu_and_K_le_one_on_U_O hw
          have hsub : |K w - ybar n * mu w| ≤ 2 := by
            calc |K w - ybar n * mu w| ≤ |K w| + |ybar n * mu w| := abs_sub _ _
              _ = K w + |ybar n| * |mu w| := by rw [abs_of_nonneg (K_nonneg w), abs_mul]
              _ ≤ 1 + 1 * 1 := add_le_add hK (mul_le_mul hyabs hmu (abs_nonneg _) (by norm_num))
              _ = 2 := by norm_num
          have hfluc := empirical_fluctuation_lower_bound (ybar n) w
          have hKnn := K_nonneg w
          have hd := hdist_UO w hw
          have hemp : γ n / 8 - 1 ≤ empV (t n) (γ n) (ybar n) w := by
            unfold empV; nlinarith
          have hexp : exp (-empV (t n) (γ n) (ybar n) w) ≤ exp 1 * exp (-γ n / 8) := by
            rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
          exact mul_le_mul (by nlinarith) hexp (exp_pos _).le (by positivity)
      rw [setIntegral_const, smul_eq_mul] at h2
      rw [Real.norm_eq_abs] at h1
      have hV := volume_U_O_real_le
      have hpos : 0 ≤ 2 * t n * (exp 1 * exp (-γ n / 8)) := by positivity
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have hprod := mul_le_mul hsq hNle (abs_nonneg _) (by positivity)
    have hstep : K₀ * γ n * (72 * t n * (exp 1 * exp (-γ n / 8))) ≤
        72 * exp 1 * K₀ / c₀ * (γ n ^ 2 * exp (-γ n / 8)) := by
      have hnn : 0 ≤ 72 * K₀ * γ n * (exp 1 * exp (-γ n / 8)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left htle hnn
      have h1 : 72 * K₀ * γ n * (exp 1 * exp (-γ n / 8)) * t n =
          K₀ * γ n * (72 * t n * (exp 1 * exp (-γ n / 8))) := by ring
      have h2 : 72 * K₀ * γ n * (exp 1 * exp (-γ n / 8)) * (γ n / c₀) =
          72 * exp 1 * K₀ / c₀ * (γ n ^ 2 * exp (-γ n / 8)) := by ring
      linarith
    linarith

/-! ### 4. Assembly: Concrete Estimator `estEmp` Satisfies `EstimatorAsymptotics` -/

private lemma estEmp_tendsto_of_line_dominance {t γ ybar : ℕ → ℝ} {L : ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    (hratio : Tendsto (fun n => t n / (t n + γ n)) atTop (𝓝 L))
    (hZO : Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0))
    (hNO : Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_O) atTop (𝓝 0)) :
    Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 (L / 2)) := by
  have hZL := lineChart_Z_asymp ht hγ hy
  have hNL_diff := lineChart_N_asymp ht hγ hy
  have hNL : Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_L) atTop (𝓝 (π * L)) := by
    have h1 := hNL_diff.add (hratio.mul (tendsto_const_nhds (x := π)))
    have hlim : 0 + L * π = π * L := by ring
    rw [hlim] at h1
    refine h1.congr (fun n => by ring)
  have hZT1 := tail1_Z_negligible ht hγ hy
  have hNT1 := tail1_N_negligible ht hγ hy
  have hZT2 := tail2_Z_negligible ht hγ hy
  have hNT2 := tail2_N_negligible ht hγ hy
  have hZtot : Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Theta)
      atTop (𝓝 (2 * π)) := by
    have heq : (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Theta) =
        (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_L +
          √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_O +
          √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Tail1 +
          √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Tail2) := by
      ext n; rw [Z_emp_Theta_eq_sum]; ring
    rw [heq]
    simpa using ((hZL.add hZO).add hZT1).add hZT2
  have hNtot : Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Theta)
      atTop (𝓝 (π * L)) := by
    have heq : (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Theta) =
        (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_L +
          √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_O +
          √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Tail1 +
          √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Tail2) := by
      ext n; rw [N_emp_Theta_eq_sum]; ring
    rw [heq]
    simpa using ((hNL.add hNO).add hNT1).add hNT2
  have hdiv := hNtot.div hZtot (by positivity : (2 * π : ℝ) ≠ 0)
  have hval : π * L / (2 * π) = L / 2 := by
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    field_simp [hpi]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
  have hsq : √((t n + γ n) * γ n) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  dsimp only [Pi.div_def, estEmp]
  field_simp [hsq]

private lemma mixture_uniform_err {a b c d r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    |(a + r * b + c) / (1 + r + d) - (1 / 2 + r * (1 / 4)) / (1 + r)| ≤
      |a - 1 / 2| + |b - 1 / 4| + |c| + |d| := by
  have hden1 : 0 < 1 + r + d := by linarith
  have hden2 : 0 < 1 + r := by linarith
  have hdiff : (a + r * b + c) / (1 + r + d) - (1 / 2 + r * (1 / 4)) / (1 + r) =
      ((a - 1 / 2) + r * (b - 1 / 4) + c) / (1 + r + d) -
      ((1 / 2 + r * (1 / 4)) / (1 + r)) * (d / (1 + r + d)) := by
    field_simp [hden1.ne', hden2.ne']; ring
  rw [hdiff]
  have h1 : |((a - 1 / 2) + r * (b - 1 / 4) + c) / (1 + r + d)| ≤
      |a - 1 / 2| + |b - 1 / 4| + |c| := by
    rw [abs_div, abs_of_pos hden1, div_le_iff₀ hden1]
    have htri : |(a - 1 / 2) + r * (b - 1 / 4) + c| ≤
        |a - 1 / 2| + r * |b - 1 / 4| + |c| := by
      calc |(a - 1 / 2) + r * (b - 1 / 4) + c|
          ≤ |(a - 1 / 2) + r * (b - 1 / 4)| + |c| := abs_add_le _ _
        _ ≤ |a - 1 / 2| + |r * (b - 1 / 4)| + |c| := by linarith [abs_add_le (a - 1 / 2) (r * (b - 1 / 4))]
        _ = |a - 1 / 2| + r * |b - 1 / 4| + |c| := by rw [abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg (a - 1 / 2), abs_nonneg (b - 1 / 4), abs_nonneg c]
  have h2 : |((1 / 2 + r * (1 / 4)) / (1 + r)) * (d / (1 + r + d))| ≤ |d| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 + r * (1 / 4)) / (1 + r)),
      abs_div, abs_of_pos hden1]
    have hmix : (1 / 2 + r * (1 / 4)) / (1 + r) ≤ 1 := by
      rw [div_le_one hden2]; linarith
    have hd_le : |d| / (1 + r + d) ≤ |d| := by
      rw [div_le_iff₀ hden1]; nlinarith [abs_nonneg d]
    nlinarith [abs_nonneg d, div_nonneg (abs_nonneg d) hden1.le]
  calc |((a - 1 / 2) + r * (b - 1 / 4) + c) / (1 + r + d) -
        ((1 / 2 + r * (1 / 4)) / (1 + r)) * (d / (1 + r + d))|
      ≤ |((a - 1 / 2) + r * (b - 1 / 4) + c) / (1 + r + d)| +
        |((1 / 2 + r * (1 / 4)) / (1 + r)) * (d / (1 + r + d))| := abs_sub _ _
    _ ≤ (|a - 1 / 2| + |b - 1 / 4| + |c|) + |d| := add_le_add h1 h2
    _ = |a - 1 / 2| + |b - 1 / 4| + |c| + |d| := by ring

/-- **Main Bridge Theorem (Zero Abstract Hypotheses)**:
    For ANY sequences `t_n → ∞`, `γ_n → ∞`, and `ybar_n` with `√(t_n) * ybar_n → 0`,
    the actual concrete empirical posterior expectation estimator
    `estEmp (t n) (γ n) (ybar n) = N_emp (t n) (γ n) (ybar n) Theta / Z_emp (t n) (γ n) (ybar n) Theta`
    satisfies `EstimatorAsymptotics t γ (fun n => estEmp (t n) (γ n) (ybar n))`. -/
theorem estEmp_satisfies_EstimatorAsymptotics {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    EstimatorAsymptotics t γ (fun n => estEmp (t n) (γ n) (ybar n)) where
  log_regime := by
    intro φ hφ ⟨C, hC, hO⟩
    let tφ : ℕ → ℝ := fun k => t (φ k)
    let γφ : ℕ → ℝ := fun k => γ (φ k)
    let yφ : ℕ → ℝ := fun k => ybar (φ k)
    have htφ : Tendsto tφ atTop atTop := ht.comp hφ.tendsto_atTop
    have hγφ : Tendsto γφ atTop atTop := hγ.comp hφ.tendsto_atTop
    have hyφ : Tendsto (fun k => √(tφ k) * yφ k) atTop (𝓝 0) := hy.comp hφ.tendsto_atTop
    have hZL := lineChart_Z_asymp htφ hγφ hyφ
    have hNL_diff := lineChart_N_asymp htφ hγφ hyφ
    have hZO := originChart_Z_asymp_log htφ hγφ hyφ hC hO
    have hNO := originChart_N_asymp_log htφ hγφ hyφ hC hO
    have hZT1 := tail1_Z_negligible htφ hγφ hyφ
    have hNT1 := tail1_N_negligible htφ hγφ hyφ
    have hZT2 := tail2_Z_negligible htφ hγφ hyφ
    have hNT2 := tail2_N_negligible htφ hγφ hyφ
    have hγt : Tendsto (fun k => γφ k / tφ k) atTop (𝓝 0) := by
      have hlogt : Tendsto (fun k => C * (log (tφ k) / tφ k)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
          simpa [rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa using (h1.comp htφ).const_mul C
      refine squeeze_zero_norm' ?_ hlogt
      filter_upwards [htφ.eventually_gt_atTop 1, hγφ.eventually_gt_atTop 0, hO] with k htk hγk hOk
      have htpos : 0 < tφ k := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hγk htpos)]
      have h1 : γφ k / tφ k ≤ (C * log (tφ k)) / tφ k := div_le_div_of_nonneg_right hOk htpos.le
      rw [mul_div_assoc] at h1
      exact h1
    have hratio : Tendsto (fun k => tφ k / (tφ k + γφ k)) atTop (𝓝 1) := by
      have heq : (fun k => tφ k / (tφ k + γφ k)) =ᶠ[atTop]
          (fun k => 1 / (1 + γφ k / tφ k)) := by
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsum : tφ k + γφ k ≠ 0 := by linarith
        field_simp [htk.ne', hsum]
      refine Tendsto.congr' heq.symm ?_
      have h1 : Tendsto (fun k => (1 : ℝ) / (1 + γφ k / tφ k)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hγt) (by norm_num)
      simpa using h1
    have hNL : Tendsto (fun k => √((tφ k + γφ k) * γφ k) * N_emp (tφ k) (γφ k) (yφ k) U_L) atTop (𝓝 π) := by
      have h1 := hNL_diff.add (hratio.mul (tendsto_const_nhds (x := π)))
      have hlim : 0 + 1 * π = π := by ring
      rw [hlim] at h1
      exact h1.congr (fun k => by ring)
    let r : ℕ → ℝ := fun k => Z_emp (tφ k) (γφ k) (yφ k) U_O / Z_emp (tφ k) (γφ k) (yφ k) U_L
    have hZL_pos : ∀ᶠ k in atTop, 0 < Z_emp (tφ k) (γφ k) (yφ k) U_L := by
      filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0,
        hZL.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 2 * π))] with k htk hγk hpos
      have hsq : 0 < √((tφ k + γφ k) * γφ k) := sqrt_pos.mpr (by positivity)
      exact pos_of_mul_pos_right hpos hsq.le
    have hZO_pos : ∀ᶠ k in atTop, 0 < Z_emp (tφ k) (γφ k) (yφ k) U_O := by
      have hlim_pos : 0 < π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) := by
        have hG := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4); positivity
      filter_upwards [htφ.eventually_gt_atTop 0, hZO.eventually (Ioi_mem_nhds hlim_pos)] with k htk hpos
      have hpre : 0 < exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) := by positivity
      exact pos_of_mul_pos_right hpos hpre.le
    refine ⟨r, ?_, ?_, ?_⟩
    · filter_upwards [hZL_pos, hZO_pos] with k h1 h2
      exact div_pos h2 h1
    · have hsqrt1 : Tendsto (fun k => √(1 + γφ k / tφ k)) atTop (𝓝 1) := by
        have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add hγt)
        simpa [Function.comp_def] using h1
      have hquot : Tendsto (fun k =>
          (exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * Z_emp (tφ k) (γφ k) (yφ k) U_O) /
          (√((tφ k + γφ k) * γφ k) * Z_emp (tφ k) (γφ k) (yφ k) U_L))
          atTop (𝓝 ratioCoeff) := by
        have h1 := hZO.div hZL (by positivity : (2 * π : ℝ) ≠ 0)
        have hval : π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) / (2 * π) = ratioCoeff := by
          unfold ratioCoeff
          have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
          have h2 : (2 : ℝ) ^ (-(7 : ℝ) / 4) / 2 = (2 : ℝ) ^ (-(11 : ℝ) / 4) := by
            rw [div_eq_mul_inv, ← rpow_neg_one (2 : ℝ), ← rpow_add (by norm_num)]; norm_num
          calc π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) / (2 * π)
              = ((2 : ℝ) ^ (-(7 : ℝ) / 4) / 2) * Gamma (1 / 4) := by field_simp [hpi]
            _ = (2 : ℝ) ^ (-(11 : ℝ) / 4) * Gamma (1 / 4) := by rw [h2]
        rwa [hval] at h1
      have hdiv_r : Tendsto (fun k =>
          ((exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * Z_emp (tφ k) (γφ k) (yφ k) U_O) /
          (√((tφ k + γφ k) * γφ k) * Z_emp (tφ k) (γφ k) (yφ k) U_L)) *
          √(1 + γφ k / tφ k) / ratioCoeff) atTop (𝓝 1) := by
        have h1 := (hquot.mul hsqrt1).div_const ratioCoeff
        simpa [div_self ratioCoeff_pos.ne'] using h1
      refine hdiv_r.congr' ?_
      filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0, hZL_pos] with k htk hγk hZLpos
      have hsq : √((tφ k + γφ k) * γφ k) =
          (tφ k) ^ ((1 : ℝ) / 2) * (γφ k) ^ ((1 : ℝ) / 2) * √(1 + γφ k / tφ k) := by
        have hfac : (tφ k + γφ k) * γφ k = tφ k * γφ k * (1 + γφ k / tφ k) := by
          field_simp [htk.ne']
        rw [hfac, sqrt_mul (by positivity), sqrt_mul htk.le, sqrt_eq_rpow, sqrt_eq_rpow]
      have hB := ratio_eq_exp_B htk hγk
      have hB' : exp (-γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * (γφ k) ^ ((1 : ℝ) / 2) =
          exp (-B_seq t γ (φ k) / 2) := by
        unfold B_seq
        have hrc : ratioCoeff ≠ 0 := ratioCoeff_pos.ne'
        have : ratioCoeff * (exp (-γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * (γφ k) ^ ((1 : ℝ) / 2)) =
            ratioCoeff * exp (-(γφ k - 1 / 2 * log (tφ k) - log (γφ k)) / 2) := by
          calc ratioCoeff * (exp (-γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * (γφ k) ^ ((1 : ℝ) / 2))
              = ratioCoeff * exp (-γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * (γφ k) ^ ((1 : ℝ) / 2) := by ring
            _ = ratioCoeff * exp (-(γφ k - 1 / 2 * log (tφ k) - log (γφ k)) / 2) := hB
        exact mul_left_cancel₀ hrc this
      have ht_split : (tφ k) ^ ((1 : ℝ) / 2) / (tφ k) ^ ((1 : ℝ) / 4) = (tφ k) ^ ((1 : ℝ) / 4) := by
        rw [← rpow_sub htk]; norm_num
      have hexp_inv : (exp (γφ k / 2))⁻¹ = exp (-γφ k / 2) := by
        rw [← exp_neg]; congr 1; ring
      dsimp only [r]
      have hne2 : (tφ k) ^ ((1 : ℝ) / 4) ≠ 0 := (rpow_pos_of_pos htk _).ne'
      have hne3 : exp (γφ k / 2) ≠ 0 := (exp_pos _).ne'
      have hne4 : exp (-B_seq t γ (φ k) / 2) ≠ 0 := (exp_pos _).ne'
      have hne5 : ratioCoeff ≠ 0 := ratioCoeff_pos.ne'
      have hne6 : √(1 + γφ k / tφ k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      have hkey : √((tφ k + γφ k) * γφ k) / (exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4)) =
          exp (-B_seq t γ (φ k) / 2) * √(1 + γφ k / tφ k) := by
        rw [hsq, ← hB']
        calc
          (tφ k) ^ ((1 : ℝ) / 2) * (γφ k) ^ ((1 : ℝ) / 2) * √(1 + γφ k / tφ k) /
              (exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4))
            = (exp (γφ k / 2))⁻¹ * ((tφ k) ^ ((1 : ℝ) / 2) / (tφ k) ^ ((1 : ℝ) / 4)) *
              (γφ k) ^ ((1 : ℝ) / 2) * √(1 + γφ k / tφ k) := by ring
          _ = exp (-γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) * (γφ k) ^ ((1 : ℝ) / 2) *
              √(1 + γφ k / tφ k) := by rw [hexp_inv, ht_split]
      have hkey' : √((tφ k + γφ k) * γφ k) =
          exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) *
          (exp (-B_seq t γ (φ k) / 2) * √(1 + γφ k / tφ k)) := by
        rw [← hkey]; field_simp [hne3, hne2]
      rw [hkey']
      field_simp [hne2, hne3, hne4, hne5, hne6, hZLpos.ne']
    · let a : ℕ → ℝ := fun k => N_emp (tφ k) (γφ k) (yφ k) U_L / Z_emp (tφ k) (γφ k) (yφ k) U_L
      let b : ℕ → ℝ := fun k => N_emp (tφ k) (γφ k) (yφ k) U_O / Z_emp (tφ k) (γφ k) (yφ k) U_O
      let c : ℕ → ℝ := fun k =>
        (N_emp (tφ k) (γφ k) (yφ k) Tail1 + N_emp (tφ k) (γφ k) (yφ k) Tail2) / Z_emp (tφ k) (γφ k) (yφ k) U_L
      let d : ℕ → ℝ := fun k =>
        (Z_emp (tφ k) (γφ k) (yφ k) Tail1 + Z_emp (tφ k) (γφ k) (yφ k) Tail2) / Z_emp (tφ k) (γφ k) (yφ k) U_L
      have ha : Tendsto a atTop (𝓝 (1 / 2)) := by
        have h1 := hNL.div hZL (by positivity : (2 * π : ℝ) ≠ 0)
        have hval : π / (2 * π) = (1 / 2 : ℝ) := by field_simp [pi_ne_zero]
        rw [hval] at h1
        refine h1.congr' ?_
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsq : √((tφ k + γφ k) * γφ k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
        dsimp only [Pi.div_def, a]; field_simp [hsq]
      have hb : Tendsto b atTop (𝓝 (1 / 4)) := by
        have hlim_pos : π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) ≠ 0 := by
          have hG := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4); positivity
        have h1 := hNO.div hZO hlim_pos
        have hval : (1 / 4 : ℝ) * (π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4)) /
            (π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4)) = 1 / 4 := by field_simp [hlim_pos]
        rw [hval] at h1
        refine h1.congr' ?_
        filter_upwards [htφ.eventually_gt_atTop 0] with k htk
        have hpre : exp (γφ k / 2) * (tφ k) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
        dsimp only [Pi.div_def, b]; field_simp [hpre]
      have hc : Tendsto c atTop (𝓝 0) := by
        have h1 := (hNT1.add hNT2).div hZL (by positivity : (2 * π : ℝ) ≠ 0)
        simp only [add_zero, zero_div] at h1
        refine h1.congr' ?_
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsq : √((tφ k + γφ k) * γφ k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
        dsimp only [Pi.div_def, c]; rw [← mul_add]; field_simp [hsq]
      have hd : Tendsto d atTop (𝓝 0) := by
        have h1 := (hZT1.add hZT2).div hZL (by positivity : (2 * π : ℝ) ≠ 0)
        simp only [add_zero, zero_div] at h1
        refine h1.congr' ?_
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsq : √((tφ k + γφ k) * γφ k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
        dsimp only [Pi.div_def, d]; rw [← mul_add]; field_simp [hsq]
      have herr_lim : Tendsto (fun k => |a k - 1 / 2| + |b k - 1 / 4| + |c k| + |d k|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => |a k - 1 / 2|) atTop (𝓝 0) := by
          simpa using (ha.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).abs
        have h2 : Tendsto (fun k => |b k - 1 / 4|) atTop (𝓝 0) := by
          simpa using (hb.sub (tendsto_const_nhds (x := (1 / 4 : ℝ)))).abs
        simpa using ((h1.add h2).add hc.abs).add hd.abs
      refine squeeze_zero_norm' ?_ herr_lim
      filter_upwards [hZL_pos, hZO_pos] with k hZLpos hZOpos
      have hrpos : 0 < r k := div_pos hZOpos hZLpos
      have hdnn : 0 ≤ d k := by
        dsimp only [d]
        have h1 : 0 ≤ Z_emp (tφ k) (γφ k) (yφ k) Tail1 :=
          setIntegral_nonneg measurableSet_Tail1 (fun w _ => (exp_pos _).le)
        have h2 : 0 ≤ Z_emp (tφ k) (γφ k) (yφ k) Tail2 :=
          setIntegral_nonneg measurableSet_Tail2 (fun w _ => (exp_pos _).le)
        exact div_nonneg (add_nonneg h1 h2) hZLpos.le
      have hest_eq : estEmp (tφ k) (γφ k) (yφ k) =
          (a k + r k * b k + c k) / (1 + r k + d k) := by
        unfold estEmp
        rw [N_emp_Theta_eq_sum, Z_emp_Theta_eq_sum]
        dsimp only [a, b, c, d, r]
        field_simp [hZLpos.ne', hZOpos.ne']
        ring
      rw [Real.norm_eq_abs, hest_eq]
      exact mixture_uniform_err hrpos hdnn
  uniform_suppression_regime := by
    intro φ hφ hγlog hγt
    let tφ : ℕ → ℝ := fun k => t (φ k)
    let γφ : ℕ → ℝ := fun k => γ (φ k)
    let yφ : ℕ → ℝ := fun k => ybar (φ k)
    have htφ : Tendsto tφ atTop atTop := ht.comp hφ.tendsto_atTop
    have hγφ : Tendsto γφ atTop atTop := hγ.comp hφ.tendsto_atTop
    have hyφ : Tendsto (fun k => √(tφ k) * yφ k) atTop (𝓝 0) := hy.comp hφ.tendsto_atTop
    have ⟨hZO, hNO⟩ := originChart_uniform_suppression_negligible htφ hγφ hyφ hγlog hγt
    have hratio : Tendsto (fun k => tφ k / (tφ k + γφ k)) atTop (𝓝 1) := by
      have heq : (fun k => tφ k / (tφ k + γφ k)) =ᶠ[atTop] (fun k => 1 / (1 + γφ k / tφ k)) := by
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsum : tφ k + γφ k ≠ 0 := by linarith
        field_simp [htk.ne', hsum]
      refine Tendsto.congr' heq.symm ?_
      have h1 : Tendsto (fun k => (1 : ℝ) / (1 + γφ k / tφ k)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hγt) (by norm_num)
      simpa using h1
    exact estEmp_tendsto_of_line_dominance htφ hγφ hyφ hratio hZO hNO
  comparable_regime := by
    intro φ hφ c hc hγt
    let tφ : ℕ → ℝ := fun k => t (φ k)
    let γφ : ℕ → ℝ := fun k => γ (φ k)
    let yφ : ℕ → ℝ := fun k => ybar (φ k)
    have htφ : Tendsto tφ atTop atTop := ht.comp hφ.tendsto_atTop
    have hγφ : Tendsto γφ atTop atTop := hγ.comp hφ.tendsto_atTop
    have hyφ : Tendsto (fun k => √(tφ k) * yφ k) atTop (𝓝 0) := hy.comp hφ.tendsto_atTop
    have hlin : ∀ᶠ k in atTop, (c / 2) * tφ k ≤ γφ k := by
      filter_upwards [htφ.eventually_gt_atTop 0,
        hγt.eventually (Ioi_mem_nhds (by linarith : c / 2 < c))] with k htk hrat
      exact ((lt_div_iff₀ htk).mp hrat).le
    have ⟨hZO, hNO⟩ := originChart_linear_gamma_negligible htφ hγφ hyφ (by positivity) hlin
    have hratio : Tendsto (fun k => tφ k / (tφ k + γφ k)) atTop (𝓝 (1 / (1 + c))) := by
      have heq : (fun k => tφ k / (tφ k + γφ k)) =ᶠ[atTop] (fun k => 1 / (1 + γφ k / tφ k)) := by
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsum : tφ k + γφ k ≠ 0 := by linarith
        field_simp [htk.ne', hsum]
      refine Tendsto.congr' heq.symm ?_
      exact (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hγt) (by linarith)
    have hres := estEmp_tendsto_of_line_dominance htφ hγφ hyφ hratio hZO hNO
    have hval : 1 / (1 + c) / 2 = 1 / (2 * (1 + c)) := by
      have hne : 1 + c ≠ 0 := by linarith
      field_simp [hne]
    rwa [hval] at hres
  overlocalized_regime := by
    intro φ hφ hγt
    let tφ : ℕ → ℝ := fun k => t (φ k)
    let γφ : ℕ → ℝ := fun k => γ (φ k)
    let yφ : ℕ → ℝ := fun k => ybar (φ k)
    have htφ : Tendsto tφ atTop atTop := ht.comp hφ.tendsto_atTop
    have hγφ : Tendsto γφ atTop atTop := hγ.comp hφ.tendsto_atTop
    have hyφ : Tendsto (fun k => √(tφ k) * yφ k) atTop (𝓝 0) := hy.comp hφ.tendsto_atTop
    have hlin : ∀ᶠ k in atTop, (1 : ℝ) * tφ k ≤ γφ k := by
      filter_upwards [htφ.eventually_gt_atTop 0, hγt.eventually_ge_atTop 1] with k htk hrat
      have := (le_div_iff₀ htk).mp hrat; linarith
    have ⟨hZO, hNO⟩ := originChart_linear_gamma_negligible htφ hγφ hyφ (by norm_num) hlin
    have hratio : Tendsto (fun k => tφ k / (tφ k + γφ k)) atTop (𝓝 0) := by
      have heq : (fun k => tφ k / (tφ k + γφ k)) =ᶠ[atTop] (fun k => (1 + γφ k / tφ k)⁻¹) := by
        filter_upwards [htφ.eventually_gt_atTop 0, hγφ.eventually_gt_atTop 0] with k htk hγk
        have hsum : tφ k + γφ k ≠ 0 := by linarith
        field_simp [htk.ne', hsum]
      refine Tendsto.congr' heq.symm ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 hγt)
    have hres := estEmp_tendsto_of_line_dominance htφ hγφ hyφ hratio hZO hNO
    simpa using hres

end
end MAIS.O69
