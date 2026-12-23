import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# MAIS-O69 (`MAIS-A6 Problem 6.1`): Exact Laplace Model Integrals (Line & Origin Charts)

## Contents
Formalizes the exact Gaussian and radial Gamma integrals underlying Sections 3–4 of
`MAIS-O69-candidate-solution.pdf` (Eqs. 4, 5, 7, 8, 10):
1. **Regular Line Chart (Section 3, Eqs. 4–5)**:
   - `gaussian_1d_integral`: `∫ u : ℝ, exp (-(a / 2) * u²) = √(2π / a)`.
   - `gaussian_1d_second_moment`: `∫ u : ℝ, u² * exp (-(a / 2) * u²) = (1 / a) * √(2π / a)`.
   - `lineModelZ_eq`: `Z_L^quad(t, γ) = 2π / √((t + γ) γ)` (Eq. 4).
   - `lineModelN_div_Z`: `N_L^quad(t, γ) / Z_L^quad(t, γ) = t / (2 (t + γ))` (Eq. 5).
2. **Isolated-Origin Chart (Section 4, Eqs. 7–8)**:
   - `originModelZ_eq`: `Z_O^model(t, γ) = π * 2^(-7/4) * Γ(1/4) * exp(-γ/2) * t^(-1/4)` (Eq. 7).
   - `originModelN_eq`: `N_O^model(t, γ) = (1/4) * Z_O^model(t, γ)` (Eq. 8).
   - `originModelN_div_Z`: `N_O^model(t, γ) / Z_O^model(t, γ) = 1 / 4`.
3. **Exact Chart Ratio (Section 4, Eq. 10)**:
   - `chart_ratio_exact`: `Z_O^model(t, γ) / Z_L^quad(t, γ) = 2^(-11/4) Γ(1/4) e^(-γ/2) t^(1/4) γ^(1/2) √(1 + γ/t)`.
-/

namespace MAIS.O69

open Real MeasureTheory Set

noncomputable section

/-! ### 1. Regular Line Chart Exact Gaussian Integrals (Eqs. 4–5) -/

/-- Exact 1D centered Gaussian integral `∫ exp(-(a/2) x²) dx = √(2π / a)` for `a > 0`. -/
theorem gaussian_1d_integral {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, exp (-(a / 2) * x ^ 2) = √(2 * π / a) := by
  have h := integral_gaussian (a / 2)
  have hdiv : π / (a / 2) = 2 * π / a := by field_simp [ha.ne']
  simpa [hdiv] using h

/-- Exact 1D Gaussian second moment `∫ x² exp(-(a/2) x²) dx = (1/a) √(2π / a)` for `a > 0`. -/
theorem gaussian_1d_second_moment {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * exp (-(a / 2) * x ^ 2) = (1 / a) * √(2 * π / a) := by
  have heven : ∫ x : ℝ, x ^ 2 * exp (-(a / 2) * x ^ 2) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2) := by
    have hint : Integrable (fun x : ℝ => x ^ 2 * exp (-(a / 2) * x ^ 2)) := by
      have hpos := integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < a / 2) (by norm_num : (-1 : ℝ) < 2)
      refine hpos.congr ?_
      filter_upwards with x
      simp
    have hsplit : (∫ x : ℝ, x ^ 2 * exp (-(a / 2) * x ^ 2)) =
        (∫ x in Iic (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2)) +
        (∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2)) := by
      have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := Set.compl_Iic
      rw [← hcompl, MeasureTheory.integral_add_compl measurableSet_Iic hint]
    have hneg : ∫ x in Iic (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2) =
        ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2) := by
      have h1 := integral_comp_neg_Iic (c := (0 : ℝ)) (f := fun x : ℝ => x ^ 2 * exp (-(a / 2) * x ^ 2))
      simp only [neg_zero, neg_sq] at h1
      exact h1
    linarith
  rw [heven]
  have hgam : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2) =
      (a / 2) ^ (-(3 : ℝ) / 2) * (1 / 2) * Gamma (3 / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := a / 2)
      (by norm_num) (by norm_num) (by positivity)
    have hcongr : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a / 2) * x ^ 2) =
        ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * exp (-(a / 2) * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      simp
    rw [hcongr, h]
    norm_num
  rw [hgam]
  have hG32 : Gamma ((3 : ℝ) / 2) = (1 / 2) * √π := by
    have h1 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  rw [hG32]
  have ha2 : 0 < a / 2 := by positivity
  have hpow : (a / 2) ^ (-(3 : ℝ) / 2) = (2 / a) * √(2 / a) := by
    have h1 : (-(3 : ℝ) / 2) = -(1 : ℝ) + (-(1 : ℝ) / 2) := by norm_num
    rw [h1, rpow_add ha2, rpow_neg_one, inv_div, neg_div, rpow_neg ha2.le, ← sqrt_eq_rpow,
      ← sqrt_inv, inv_div]
  rw [hpow]
  have hsq : √(2 * π / a) = √(2 / a) * √π := by
    rw [← sqrt_mul (by positivity)]
    congr 1; ring
  rw [hsq]
  ring

/-- Quadratic model partition function for the regular line chart (Eq. 4). -/
def lineModelZ (t γ : ℝ) : ℝ :=
  (∫ u : ℝ, exp (-((t + γ) / 2) * u ^ 2)) * (∫ v : ℝ, exp (-(γ / 2) * v ^ 2))

/-- Quadratic model numerator `∫∫ (t/2) u² exp(-((t+γ)/2) u² - (γ/2) v²) du dv` (Eq. 5). -/
def lineModelN (t γ : ℝ) : ℝ :=
  (t / 2) * (∫ u : ℝ, u ^ 2 * exp (-((t + γ) / 2) * u ^ 2)) * (∫ v : ℝ, exp (-(γ / 2) * v ^ 2))

/-- **Eq. (4)**: `Z_L^quad(t, γ) = 2π / √((t + γ) γ)` for `t > 0, γ > 0`. -/
theorem lineModelZ_eq {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    lineModelZ t γ = 2 * π / √((t + γ) * γ) := by
  unfold lineModelZ
  rw [gaussian_1d_integral (by linarith), gaussian_1d_integral hγ]
  rw [← sqrt_mul (by positivity)]
  have hmul : (2 * π / (t + γ)) * (2 * π / γ) = (2 * π) ^ 2 / ((t + γ) * γ) := by
    field_simp [(by linarith : t + γ ≠ 0), hγ.ne']
  rw [hmul, sqrt_div (by positivity), sqrt_sq (by positivity)]

theorem lineModelZ_pos {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) : 0 < lineModelZ t γ := by
  rw [lineModelZ_eq ht hγ]
  positivity

/-- **Eq. (5)**: Exact line-chart estimator value `N_L^quad / Z_L^quad = t / (2 (t + γ))`. -/
theorem lineModelN_div_Z {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    lineModelN t γ / lineModelZ t γ = t / (2 * (t + γ)) := by
  unfold lineModelN lineModelZ
  rw [gaussian_1d_second_moment (by linarith : 0 < t + γ),
    gaussian_1d_integral (by linarith : 0 < t + γ), gaussian_1d_integral hγ]
  have h1 : √(2 * π / (t + γ)) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have h2 : √(2 * π / γ) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have h3 : t + γ ≠ 0 := by linarith
  field_simp [h1, h2, h3]

/-! ### 2. Isolated-Origin Chart Exact Radial Gamma Integrals (Eqs. 7–8) -/

/-- Radial model partition function for the isolated-origin chart (Eq. 7):
    `Z_O^model(t, γ) = e^(-γ/2) * 2π ∫₀^∞ r exp(-(t/2) r⁸) dr`. -/
def originModelZ (t γ : ℝ) : ℝ :=
  exp (-γ / 2) * (2 * π * ∫ r in Ioi (0 : ℝ), r * exp (-(t / 2) * r ^ 8))

/-- Radial model numerator for the isolated-origin chart (Eq. 8):
    `N_O^model(t, γ) = e^(-γ/2) * 2π ∫₀^∞ ((t/2) r⁸) * r exp(-(t/2) r⁸) dr`. -/
def originModelN (t γ : ℝ) : ℝ :=
  exp (-γ / 2) * (2 * π * ∫ r in Ioi (0 : ℝ), ((t / 2) * r ^ 8) * r * exp (-(t / 2) * r ^ 8))

/-- **Eq. (7)**: Exact origin radial integral
    `Z_O^model(t, γ) = π * 2^(-7/4) * Γ(1/4) * exp(-γ/2) * t^(-1/4)`. -/
theorem originModelZ_eq {t γ : ℝ} (ht : 0 < t) :
    originModelZ t γ =
      π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) * exp (-γ / 2) * t ^ (-(1 : ℝ) / 4) := by
  unfold originModelZ
  have hint : ∫ r in Ioi (0 : ℝ), r * exp (-(t / 2) * r ^ 8) =
      (t / 2) ^ (-(1 : ℝ) / 4) * (1 / 8) * Gamma (1 / 4) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 8) (q := 1) (b := t / 2)
      (by norm_num) (by norm_num) (by positivity)
    have hcongr : ∫ r in Ioi (0 : ℝ), r * exp (-(t / 2) * r ^ 8) =
        ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * exp (-(t / 2) * r ^ (8 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [rpow_one, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [hcongr, h]
    norm_num
  rw [hint]
  have hpow : (t / 2) ^ (-(1 : ℝ) / 4) = t ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [div_rpow ht.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num)]
    norm_num
  have h2pow : (2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 8)) = (2 : ℝ) ^ (-(7 : ℝ) / 4) := by
    have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) := by norm_num
    have h1 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (rpow_one 2).symm
    rw [h8]
    calc
      (2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ)))
        = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ))) := by
            nth_rw 1 [h1]
      _ = (2 : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) / 4 + -(3 : ℝ))) := by
            rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (-(7 : ℝ) / 4) := by norm_num
  rw [hpow]
  calc
    exp (-γ / 2) * (2 * π * (t ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 8) * Gamma (1 / 4)))
      = π * ((2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 8))) * Gamma (1 / 4) * exp (-γ / 2) *
          t ^ (-(1 : ℝ) / 4) := by ring
    _ = π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) * exp (-γ / 2) * t ^ (-(1 : ℝ) / 4) := by
          rw [h2pow]

/-- **Eq. (8)**: Exact origin radial numerator `N_O^model(t, γ) = (1/4) * Z_O^model(t, γ)`. -/
theorem originModelN_eq {t γ : ℝ} (ht : 0 < t) :
    originModelN t γ = (1 / 4) * originModelZ t γ := by
  unfold originModelN
  have hint : ∫ r in Ioi (0 : ℝ), ((t / 2) * r ^ 8) * r * exp (-(t / 2) * r ^ 8) =
      (t / 2) * ((t / 2) ^ (-(5 : ℝ) / 4) * (1 / 8) * Gamma (5 / 4)) := by
    have h1 : ∫ r in Ioi (0 : ℝ), ((t / 2) * r ^ 8) * r * exp (-(t / 2) * r ^ 8) =
        (t / 2) * ∫ r in Ioi (0 : ℝ), r ^ (9 : ℝ) * exp (-(t / 2) * r ^ (8 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have h9 : r ^ (9 : ℝ) = r ^ 8 * r := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
      have h8 : r ^ (8 : ℝ) = r ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      rw [h9, h8]; ring
    rw [h1]
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 8) (q := 9) (b := t / 2)
      (by norm_num) (by norm_num) (by positivity)
    rw [h]
    norm_num
  rw [hint]
  have hG54 : Gamma ((5 : ℝ) / 4) = (1 / 4) * Gamma (1 / 4) := by
    have h1 : (5 : ℝ) / 4 = (1 / 4 : ℝ) + 1 := by norm_num
    rw [h1, Gamma_add_one (by norm_num)]
  have hpow : (t / 2) * (t / 2) ^ (-(5 : ℝ) / 4) = (t / 2) ^ (-(1 : ℝ) / 4) := by
    have ht2 : 0 < t / 2 := by positivity
    nth_rw 1 [← rpow_one (t / 2)]
    rw [← rpow_add ht2]
    norm_num
  rw [hG54]
  have hZ : originModelZ t γ =
      exp (-γ / 2) * (2 * π * ((t / 2) ^ (-(1 : ℝ) / 4) * (1 / 8) * Gamma (1 / 4))) := by
    unfold originModelZ
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 8) (q := 1) (b := t / 2)
      (by norm_num) (by norm_num) (by positivity)
    have hcongr : ∫ r in Ioi (0 : ℝ), r * exp (-(t / 2) * r ^ 8) =
        ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * exp (-(t / 2) * r ^ (8 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [rpow_one, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [hcongr, h]
    norm_num
  rw [hZ]
  calc
    exp (-γ / 2) * (2 * π * ((t / 2) * ((t / 2) ^ (-(5 : ℝ) / 4) * (1 / 8) * ((1 / 4) * Gamma (1 / 4)))))
      = (1 / 4) * (exp (-γ / 2) * (2 * π * (((t / 2) * (t / 2) ^ (-(5 : ℝ) / 4)) * (1 / 8) * Gamma (1 / 4)))) := by
          ring
    _ = (1 / 4) * (exp (-γ / 2) * (2 * π * ((t / 2) ^ (-(1 : ℝ) / 4) * (1 / 8) * Gamma (1 / 4)))) := by
          rw [hpow]

theorem originModelZ_pos {t γ : ℝ} (ht : 0 < t) : 0 < originModelZ t γ := by
  rw [originModelZ_eq ht]
  have hG : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  positivity

/-- **Eq. (8) Ratio**: Exact origin-chart estimator value `N_O^model / Z_O^model = 1 / 4`. -/
theorem originModelN_div_Z {t γ : ℝ} (ht : 0 < t) :
    originModelN t γ / originModelZ t γ = 1 / 4 := by
  rw [originModelN_eq ht]
  have hpos : originModelZ t γ ≠ 0 := (originModelZ_pos ht).ne'
  field_simp [hpos]

/-! ### 3. Exact Origin-to-Line Chart Ratio (Eq. 10) -/

/-- **Eq. (10) (Exact Model Ratio)**: for all `t > 0, γ > 0`,
    `Z_O^model(t, γ) / Z_L^quad(t, γ) = 2^(-11/4) Γ(1/4) e^(-γ/2) t^(1/4) γ^(1/2) √(1 + γ/t)`.
    When `γ = o(t)`, `√(1 + γ/t) = 1 + o(1)`, yielding Eq. (10). -/
theorem chart_ratio_exact {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    originModelZ t γ / lineModelZ t γ =
      (2 : ℝ) ^ (-(11 : ℝ) / 4) * Gamma (1 / 4) * exp (-γ / 2) *
        t ^ ((1 : ℝ) / 4) * γ ^ ((1 : ℝ) / 2) * √(1 + γ / t) := by
  rw [originModelZ_eq ht, lineModelZ_eq ht hγ]
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  have h2pow : (2 : ℝ) ^ (-(7 : ℝ) / 4) / 2 = (2 : ℝ) ^ (-(11 : ℝ) / 4) := by
    rw [div_eq_mul_inv, ← rpow_neg_one (2 : ℝ), ← rpow_add (by norm_num)]
    norm_num
  have hsqrt : √((t + γ) * γ) = t ^ ((1 : ℝ) / 2) * γ ^ ((1 : ℝ) / 2) * √(1 + γ / t) := by
    have hfac : (t + γ) * γ = t * γ * (1 + γ / t) := by field_simp [ht.ne']
    rw [hfac, sqrt_mul (by positivity), sqrt_mul ht.le, sqrt_eq_rpow, sqrt_eq_rpow]
  have htpow : t ^ (-(1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) = t ^ ((1 : ℝ) / 4) := by
    rw [← rpow_add ht]
    norm_num
  rw [div_div_eq_mul_div, hsqrt]
  calc
    π * (2 : ℝ) ^ (-(7 : ℝ) / 4) * Gamma (1 / 4) * exp (-γ / 2) * t ^ (-(1 : ℝ) / 4) *
        (t ^ ((1 : ℝ) / 2) * γ ^ ((1 : ℝ) / 2) * √(1 + γ / t)) / (2 * π)
      = ((2 : ℝ) ^ (-(7 : ℝ) / 4) / 2) * Gamma (1 / 4) * exp (-γ / 2) *
          (t ^ (-(1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2)) * γ ^ ((1 : ℝ) / 2) * √(1 + γ / t) := by
            field_simp [hpi]
    _ = (2 : ℝ) ^ (-(11 : ℝ) / 4) * Gamma (1 / 4) * exp (-γ / 2) *
          t ^ ((1 : ℝ) / 4) * γ ^ ((1 : ℝ) / 2) * √(1 + γ / t) := by
            rw [h2pow, htpow]

end

end MAIS.O69
