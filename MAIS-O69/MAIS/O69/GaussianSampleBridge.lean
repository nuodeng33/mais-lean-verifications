/-
Copyright (c) 2026 MAIS Community Formalization Contributors.
Licensed under CC BY 4.0 (aligned with source candidate note).

Independent standard Gaussian sample-mean bridge for MAIS-O69 (MAIS-A6 Problem 6.1):
  Discharges the `IsBigOInProb P Ybar (fun n => n^(-1/2))` hypothesis of
  `ProbabilityLift.lean` directly from i.i.d. standard Gaussian samples
  `Y_0, Y_1, ... ~ N(0, 1)` (`Measure.map (Y i) P = gaussianReal 0 1`) via
  variance additivity (`IndepFun.variance_sum`) and Chebyshev's inequality
  (`meas_ge_le_variance_div_sq`).

  Produces the completely unconditional end-to-end theorems:
  - `empiricalSampleMean_eq_sampleMean`
  - `empiricalSampleMean_isBigOInProb_of_iid_gaussian`
  - `mais_o69_theorem_1_iid_gaussian`
  - `mais_o69_theorem_1_iid_gaussian_canonical_temp` (at `t_n = n / log n`)
-/

import MAIS.O69.ProbabilityLift
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

namespace MAIS.O69

open Real Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

/-- Empirical sample mean `Ȳ_n(ω) = (1 / n) ∑_{i=0}^{n-1} Y_i(ω)`. -/
def empiricalSampleMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)

/-- Compatibility with `ModelAndBounds.sampleMean` on `Fin n → ℝ`. -/
lemma empiricalSampleMean_eq_sampleMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalSampleMean Y n ω = sampleMean (fun i : Fin n => Y i.val ω) := by
  rw [empiricalSampleMean, sampleMean, div_eq_inv_mul, one_div, Fin.sum_univ_eq_sum_range (fun i => Y i ω) n]

/-- Every standard Gaussian random variable `Y ~ N(0, 1)` belongs to `L²(P)`. -/
lemma memLp_two_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P)
    (hX_law : P.map X = gaussianReal 0 1) :
    MemLp X 2 P := by
  have hmem : MemLp id (2 : ENNReal) (P.map X) := by
    rw [hX_law]
    exact memLp_id_gaussianReal' 2 (by simp)
  exact (memLp_map_measure_iff hmem.aestronglyMeasurable hX_meas).mp hmem

/-- Every standard Gaussian random variable `Y ~ N(0, 1)` has mean `0`. -/
lemma integral_eq_zero_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P)
    (hX_law : P.map X = gaussianReal 0 1) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX_meas aestronglyMeasurable_id
  rw [← h1, hX_law, integral_id_gaussianReal]

/-- Every standard Gaussian random variable `Y ~ N(0, 1)` has variance `1`. -/
lemma variance_eq_one_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P)
    (hX_law : P.map X = gaussianReal 0 1) :
    variance X P = 1 := by
  rw [← variance_id_map hX_meas, hX_law, variance_id_gaussianReal]
  simp

/-- **Chebyshev `O_P(n^(-1/2))` Bridge for i.i.d. `N(0, 1)` Samples**:
    If `Y_0, Y_1, ...` are pairwise independent (in particular i.i.d.) standard
    Gaussian random variables on `(Ω, P)`, then their empirical sample mean
    `Ȳ_n = (1 / n) ∑_{i < n} Y_i` satisfies `Ȳ_n = O_P(n^(-1/2))`. -/
theorem empiricalSampleMean_isBigOInProb_of_iid_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_law : ∀ i, P.map (Y i) = gaussianReal 0 1)
    (hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P) :
    IsBigOInProb P (empiricalSampleMean Y) (fun n => (n : ℝ) ^ (-(1 : ℝ) / 2)) := by
  have hY_memLp : ∀ i, MemLp (Y i) 2 P := fun i =>
    memLp_two_of_gaussian (hY_meas i) (hY_law i)
  have hY_int : ∀ i, Integrable (Y i) P := fun i =>
    (hY_memLp i).integrable one_le_two
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i =>
    integral_eq_zero_of_gaussian (hY_meas i) (hY_law i)
  have hY_var : ∀ i, variance (Y i) P = 1 := fun i =>
    variance_eq_one_of_gaussian (hY_meas i) (hY_law i)
  intro η hη
  refine ⟨√(1 / η) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  set M : ℝ := √(1 / η) + 1
  have hM_pos : 0 < M := by positivity
  have hsum_memLp : MemLp (fun ω => ∑ i ∈ Finset.range n, Y i ω) 2 P := by
    simpa [Finset.sum_apply] using
      memLp_finsetSum (Finset.range n) (fun i _ => hY_memLp i)
  have hbar_eq : empiricalSampleMean Y n =
      fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i ω) := by
    ext ω
    simp [empiricalSampleMean, div_eq_inv_mul]
  have hbar_memLp : MemLp (empiricalSampleMean Y n) 2 P := by
    rw [hbar_eq]
    exact hsum_memLp.const_mul (n : ℝ)⁻¹
  have hbar_mean : ∫ ω, empiricalSampleMean Y n ω ∂P = 0 := by
    rw [hbar_eq, integral_const_mul, integral_finsetSum _ (fun i _ => hY_int i)]
    simp [hY_mean]
  have hsum_var : variance (fun ω => ∑ i ∈ Finset.range n, Y i ω) P = (n : ℝ) := by
    have hv := IndepFun.variance_sum (s := Finset.range n) (X := Y) (μ := P)
      (fun i _ => hY_memLp i) (fun i _ j _ hij => hY_indep hij)
    have hfun : (∑ i ∈ Finset.range n, Y i) = fun ω => ∑ i ∈ Finset.range n, Y i ω := by
      ext ω; simp
    rw [← hfun, hv]
    simp [hY_var]
  have hbar_var : variance (empiricalSampleMean Y n) P = (n : ℝ)⁻¹ := by
    rw [hbar_eq, variance_const_mul, hsum_var]
    field_simp
  have hc_pos : 0 < M * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
    mul_pos hM_pos (Real.rpow_pos_of_pos hn_pos _)
  have hsub : {ω | M * (n : ℝ) ^ (-(1 : ℝ) / 2) < |empiricalSampleMean Y n ω|} ⊆
      {ω | M * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤
        |empiricalSampleMean Y n ω - ∫ x, empiricalSampleMean Y n x ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hbar_mean, sub_zero] at hω ⊢
    exact le_of_lt hω
  have hcheb := meas_ge_le_variance_div_sq hbar_memLp hc_pos
  have hsq : (M * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = M ^ 2 * (n : ℝ)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hn_pos.le]
    norm_num
    left
    exact Real.rpow_neg_one (n : ℝ)
  have hbound : variance (empiricalSampleMean Y n) P /
      (M * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤ η := by
    rw [hbar_var, hsq]
    have hrat : (n : ℝ)⁻¹ / (M ^ 2 * (n : ℝ)⁻¹) = (M ^ 2)⁻¹ := by
      field_simp [hn_pos.ne', hM_pos.ne']
    rw [hrat]
    have hM_gt : √(1 / η) < M := by dsimp [M]; linarith
    have hM2_gt : 1 / η < M ^ 2 := by
      have hsq1 : (√(1 / η)) ^ 2 = 1 / η := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (1 / η)]
    have h1 : (M ^ 2)⁻¹ < (1 / η)⁻¹ :=
      inv_strictAnti₀ (by positivity) hM2_gt
    rw [one_div, inv_inv] at h1
    exact h1.le
  calc
    P {ω | M * (n : ℝ) ^ (-(1 : ℝ) / 2) < |empiricalSampleMean Y n ω|}
        ≤ P {ω | M * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤
            |empiricalSampleMean Y n ω - ∫ x, empiricalSampleMean Y n x ∂P|} :=
          measure_mono hsub
    _ ≤ ENNReal.ofReal (variance (empiricalSampleMean Y n) P /
          (M * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2) :=
          hcheb
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hbound

/-- **End-to-End Theorem 1 Directly from i.i.d. `N(0, 1)` Samples**:
    Eliminates even the `IsBigOInProb` hypothesis by deriving it from independent
    standard Gaussian observations `Y_i ~ N(0, 1)` and their empirical sample mean
    `Ȳ_n = (1 / n) ∑_{i=0}^{n-1} Y_i`. -/
theorem mais_o69_theorem_1_iid_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {t γ : ℕ → ℝ} {Y : ℕ → Ω → ℝ}
    (ht : Tendsto t atTop atTop)
    (hγ : Tendsto γ atTop atTop)
    (htn : Tendsto (fun n => t n / (n : ℝ)) atTop (𝓝 0))
    (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_law : ∀ i, P.map (Y i) = gaussianReal 0 1)
    (hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P) :
    (TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (1 / 2 : ℝ)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq t γ) atTop (𝓝 s) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => transitionLimit s)) ∧
    (Tendsto (D_seq t γ) atTop atBot →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (1 / 4 : ℝ))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / t n) atTop (𝓝 c) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => 1 / (2 * (1 + c)))) ∧
    (Tendsto (fun n => γ n / t n) atTop atTop →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (empiricalSampleMean Y n ω)) atTop
        (fun _ => (0 : ℝ))) :=
  mais_o69_theorem_1_in_probability ht hγ htn
    (empiricalSampleMean_isBigOInProb_of_iid_gaussian hY_meas hY_law hY_indep)

/-- **Canonical-Temperature End-to-End Theorem 1 from i.i.d. `N(0, 1)` Samples**:
    Instantiates `t_n = n / log n` directly on i.i.d. standard Gaussian samples
    `Y_0, Y_1, ... ~ N(0, 1)` — zero abstract interfaces, zero assumed `O_P` bounds. -/
theorem mais_o69_theorem_1_iid_gaussian_canonical_temp {Ω : Type*} [MeasurableSpace Ω]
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
  mais_o69_theorem_1_iid_gaussian canonicalTemp_tendsto_atTop hγ
    canonicalTemp_div_n_tendsto_zero hY_meas hY_law hY_indep

end

end MAIS.O69
