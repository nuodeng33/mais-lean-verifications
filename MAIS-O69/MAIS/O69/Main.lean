/-
Copyright (c) 2026 MAIS Community Formalization Contributors.
Licensed under CC BY 4.0 (aligned with source candidate note).

Original Problem:
  MAIS-O69 (MAIS-A6 Problem 6.1): "When does the localized posterior estimate
  the local learning coefficient?"
  Authors: Claude Fable 5 (directed by Lionel Levine), audited by GPT 5.6 Sol.
  Source: https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O69.md

Original Candidate Solution Formalized Here:
  "MAIS-O69: The Sharp Gaussian-Localization Window — A candidate solution for
  the idealized exact-expectation estimator"
  Author: OpenAI Codex (prompted and submitted by Svyatoslav Novikov, @kumino)
  GitHub Issue: https://github.com/Math-for-AI-Safety/MAIS/issues/10
  PDF: https://github.com/user-attachments/files/30684814/MAIS-O69-candidate-solution.pdf
  License: CC BY 4.0

End-to-End Formalization Coverage (v3 — Zero Abstract Interfaces, Direct i.i.d. N(0,1) Samples):
  This Lean 4.37.1 package verifies the complete Theorem 1 of MAIS-O69 end-to-end
  directly from i.i.d. standard Gaussian samples `Y_0, Y_1, ... ~ N(0, 1)` and the
  concrete 2D compact-domain empirical posterior expectation estimator
  `estEmp t γ ybar = N_emp t γ ybar Theta / Z_emp t γ ybar Theta` on
  `Theta = {w ∈ ℝ² : w₁² + w₂² ≤ 9}`:
  1. `ModelAndBounds.lean`: exact zero-set `K(w) = 0 ↔ w₁ = 1 ∨ w = (0, 0)`,
     empirical loss expansion (Eq. 1), completing-the-square identity (Eqs. 2–3),
     Lemma 1 tail-retention bound, origin-ball bounds, and Young-inequality uniform
     suppression potential bound (Eq. 13).
  2. `LaplaceIntegrals.lean`: exact 1D/2D Gaussian integrals for the regular line chart
     (Eqs. 4–5), exact radial Gamma integrals for the isolated-origin chart (Eqs. 7–8),
     and exact model chart ratio (Eq. 10).
  3. `WindowAndRegimes.lean`: `D_n ↔ B_n` asymptotic bridges, transition ratio `R_s`,
     uniform exponential suppression, and the subsequence-principle Theorem 1 suite.
  4. `LineAndTailLaplace.lean`: concrete 2D Lebesgue integrals `Z_emp, N_emp` on
     `Theta = U_L ∪ U_O ∪ Tail1 ∪ Tail2`, uniform 2D line-chart Laplace approximation
     (`lineChart_Z_asymp`, `lineChart_N_asymp`), and complement negligibility
     (`tail1_*_negligible`, `tail2_*_negligible`).
  5. `OriginLaplace.lean`: exact 2D polar change-of-variables (`integral_2d_originZ`,
     `integral_2d_originN`), log-regime DCT on `U_O` (`originChart_Z_asymp_log`,
     `originChart_N_asymp_log`), uniform-suppression & linear-gamma origin negligibility,
     and unconditional construction `estEmp_satisfies_EstimatorAsymptotics`.
  6. `ProbabilityLift.lean`: `IsBigOInProb` (`O_P`), Lemma 1 probabilistic scale
     separation (`Ȳ_n = O_P(n^(-1/2))`, `t_n / n → 0` ⇒ `√(t_n) Ȳ_n →_P 0`),
     uniform-in-`ybar` stability, forward & converse lifts between deterministic
     and in-probability convergence (`TendstoInMeasure`), unconditional Theorem 1
     in probability (`mais_o69_theorem_1_in_probability`), and canonical schedule
     instantiation `t_n = n / log n` (`mais_o69_theorem_1_canonical_temp`).
  7. `GaussianSampleBridge.lean`: direct Chebyshev `O_P(n^(-1/2))` proof from
     independent `N(0, 1)` samples `Y_0, Y_1, ...` (`empiricalSampleMean_isBigOInProb_of_iid_gaussian`),
     discharging `IsBigOInProb` completely and yielding `mais_o69_theorem_1_iid_gaussian`
     and `mais_o69_theorem_1_iid_gaussian_canonical_temp`.
-/

import MAIS.O69.ModelAndBounds
import MAIS.O69.LaplaceIntegrals
import MAIS.O69.WindowAndRegimes
import MAIS.O69.LineAndTailLaplace
import MAIS.O69.OriginLaplace
import MAIS.O69.ProbabilityLift
import MAIS.O69.GaussianSampleBridge

namespace MAIS.O69

open Real Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact two-chart model mixture identity bridging `LaplaceIntegrals` to the mixture ratio
    used in Eq. (9) of `WindowAndRegimes`:
    `(N_L^quad + N_O^model) / (Z_L^quad + Z_O^model) = (t/(2(t+γ)) + r/4) / (1 + r)`
    where `r = Z_O^model / Z_L^quad`. -/
theorem twoChartModelEst_eq {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    (lineModelN t γ + originModelN t γ) / (lineModelZ t γ + originModelZ t γ) =
      (t / (2 * (t + γ)) + (originModelZ t γ / lineModelZ t γ) * (1 / 4)) /
        (1 + originModelZ t γ / lineModelZ t γ) := by
  have hZL : lineModelZ t γ ≠ 0 := (lineModelZ_pos ht hγ).ne'
  have hZO : originModelZ t γ ≠ 0 := (originModelZ_pos ht).ne'
  have hsum : lineModelZ t γ + originModelZ t γ ≠ 0 :=
    (add_pos (lineModelZ_pos ht hγ) (originModelZ_pos ht)).ne'
  have hNL : lineModelN t γ = (t / (2 * (t + γ))) * lineModelZ t γ := by
    have := lineModelN_div_Z ht hγ
    rwa [div_eq_iff hZL] at this
  have hNO : originModelN t γ = (1 / 4) * originModelZ t γ := originModelN_eq ht
  rw [hNL, hNO]
  field_simp [hZL, hsum]

/-- Abstract packaged suite for **MAIS-O69 Theorem 1** under `EstimatorAsymptotics t γ est`.
    (Discharged unconditionally for the concrete estimator `estEmp` by
    `estEmp_satisfies_EstimatorAsymptotics` in `OriginLaplace.lean`.) -/
theorem mais_o69_theorem_1_suite {t γ est : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hA : EstimatorAsymptotics t γ est) :
    (Tendsto est atTop (𝓝 (1 / 2)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq t γ) atTop (𝓝 s) →
      Tendsto est atTop (𝓝 (transitionLimit s))) ∧
    (Tendsto (D_seq t γ) atTop atBot → Tendsto est atTop (𝓝 (1 / 4))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / t n) atTop (𝓝 c) →
      Tendsto est atTop (𝓝 (1 / (2 * (1 + c))))) ∧
    (Tendsto (fun n => γ n / t n) atTop atTop → Tendsto est atTop (𝓝 0)) :=
  ⟨theorem_1_sharp_window_iff ht hγ hA,
   fun _ hD => theorem_1_leakage_transition ht hA hD,
   fun hD => theorem_1_origin_dominance ht hγ hA hD,
   fun hc h => theorem_1_comparable_pin hA hc h,
   fun h => theorem_1_overlocalized hA h⟩

/-- **Unconditional Deterministic MAIS-O69 Theorem 1 (Concrete Estimator `estEmp`)**:
    Applies directly to the concrete 2D compact-domain empirical posterior expectation
    estimator `estEmp (t n) (γ n) (ybar n)` for any deterministic `(ybar n)` with
    `√(t n) * ybar n → 0`, with ZERO abstract `EstimatorAsymptotics` hypotheses. -/
theorem mais_o69_theorem_1_deterministic_concrete {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    (Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 (1 / 2)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq t γ) atTop (𝓝 s) →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 (transitionLimit s))) ∧
    (Tendsto (D_seq t γ) atTop atBot →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 (1 / 4))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / t n) atTop (𝓝 c) →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 (1 / (2 * (1 + c))))) ∧
    (Tendsto (fun n => γ n / t n) atTop atTop →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 0)) :=
  mais_o69_theorem_1_suite ht hγ (estEmp_satisfies_EstimatorAsymptotics ht hγ hy)

/-- **End-to-End Main Theorem for MAIS-O69 (In Probability, General `O_P(n^(-1/2))` Mean)**:
    Re-exports `mais_o69_theorem_1_in_probability` directly from `Main.lean`. -/
theorem mais_o69_theorem_1_end_to_end {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {t γ : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (htn : Tendsto (fun n => t n / (n : ℝ)) atTop (𝓝 0))
    (hY : IsBigOInProb P Ybar (fun n => (n : ℝ) ^ (-(1 : ℝ) / 2))) :
    (TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (1 / 2 : ℝ)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq t γ) atTop (𝓝 s) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop
        (fun _ => transitionLimit s)) ∧
    (Tendsto (D_seq t γ) atTop atBot →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (1 / 4 : ℝ))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / t n) atTop (𝓝 c) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop
        (fun _ => 1 / (2 * (1 + c)))) ∧
    (Tendsto (fun n => γ n / t n) atTop atTop →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (0 : ℝ))) :=
  mais_o69_theorem_1_in_probability ht hγ htn hY

/-- **Complete End-to-End Main Theorem for MAIS-O69 (Direct i.i.d. `N(0, 1)` Samples, `t_n = n / log n`)**:
    Zero abstract interfaces and zero assumed `O_P` bounds: starts directly from
    independent standard Gaussian observations `Y_0, Y_1, ... ~ N(0, 1)`, forms the
    empirical sample mean `Ȳ_n = (1 / n) ∑_{i < n} Y_i`, evaluates the concrete 2D
    compact-domain empirical posterior expectation `estEmp (n / log n) (γ n) Ȳ_n`,
    and proves the exact sharp localization window (`↔`) together with all four
    boundary/off-window limits in probability. -/
theorem mais_o69_complete_end_to_end_iid_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → ℝ} {Y : ℕ → Ω → ℝ}
    (hγ : Tendsto γ atTop atTop)
    (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_law : ∀ i, P.map (Y i) = gaussianReal 0 1)
    (hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P) :
    (TendstoInMeasure P
        (fun n ω => estEmp (canonicalTemp n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (1 / 2 : ℝ)) ↔
      Tendsto (fun n => γ n / canonicalTemp n) atTop (𝓝 0) ∧
        Tendsto (D_seq canonicalTemp γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq canonicalTemp γ) atTop (𝓝 s) →
      TendstoInMeasure P
        (fun n ω => estEmp (canonicalTemp n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => transitionLimit s)) ∧
    (Tendsto (D_seq canonicalTemp γ) atTop atBot →
      TendstoInMeasure P
        (fun n ω => estEmp (canonicalTemp n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (1 / 4 : ℝ))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / canonicalTemp n) atTop (𝓝 c) →
      TendstoInMeasure P
        (fun n ω => estEmp (canonicalTemp n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => 1 / (2 * (1 + c)))) ∧
    (Tendsto (fun n => γ n / canonicalTemp n) atTop atTop →
      TendstoInMeasure P
        (fun n ω => estEmp (canonicalTemp n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (0 : ℝ))) :=
  mais_o69_theorem_1_iid_gaussian_canonical_temp hγ hY_meas hY_law hY_indep

end

end MAIS.O69
