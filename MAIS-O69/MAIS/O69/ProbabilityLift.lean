/-
Copyright (c) 2026 MAIS Community Formalization Contributors.
Licensed under CC BY 4.0 (aligned with source candidate note).

Convergence-in-probability lift for MAIS-O69 (MAIS-A6 Problem 6.1):
  Lifts the deterministic concrete-estimator theorems of `OriginLaplace`
  (`estEmp_satisfies_EstimatorAsymptotics`) to convergence in probability
  (`MeasureTheory.TendstoInMeasure`) for random empirical sample means
  `Ȳ_n = O_P(n^(-1/2))` with `t_n / n → 0` (including the canonical inverse
  temperature schedule `t_n = n / log n`).

  Provides:
  1. `IsBigOInProb` (`O_P(a_n)` definition) and `tendstoInMeasure_sqrt_mul_of_bigO`:
     `Ȳ_n = O_P(n^(-1/2))` and `t_n / n → 0` imply `√(t_n) Ȳ_n →_P 0`.
  2. `uniform_estEmp_of_deterministic`: uniform-in-`ybar` stability around `0`.
  3. `tendstoInMeasure_estEmp_of_deterministic`: forward lift from deterministic
     convergence (for all `√(t_n) ȳ_n → 0`) to convergence in probability.
  4. `deterministic_witness_of_tendstoInMeasure`: converse extraction of a
     deterministic realization `(ȳ_n)` with `√(t_n) ȳ_n → 0` and
     `estEmp(t_n, γ_n, ȳ_n) → L` from convergence in probability on any
     probability space `[IsProbabilityMeasure P]`.
  5. Unconditional concrete-estimator Theorem 1 suite in probability
     (`mais_o69_theorem_1_in_probability` and all five regimes) with ZERO
     abstract `EstimatorAsymptotics` hypotheses, plus concrete instantiation for
     `t_n = n / log n` (`mais_o69_theorem_1_canonical_temp`).
-/

import MAIS.O69.OriginLaplace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace MAIS.O69

open Real Filter Topology MeasureTheory

noncomputable section

/-- Standard stochastic boundedness `X_n = O_P(a_n)`:
    for every `η > 0`, there exists `M > 0` such that eventually
    `P({ω | M * a_n < |X_n(ω)|}) ≤ η`. -/
def IsBigOInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, P {ω | M * a n < |X n ω|} ≤ ENNReal.ofReal η

/-- Helper: in `ENNReal`, `f n → 0` iff for every `η > 0`, eventually `f n ≤ ENNReal.ofReal η`. -/
private lemma ennreal_tendsto_zero_of_eventually_le {f : ℕ → ENNReal}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    cases ε with
    | top => exact ⟨1, by norm_num, le_top⟩
    | coe r =>
      have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hε
      refine ⟨(r : ℝ), hr, ?_⟩
      simp [ENNReal.ofReal_coe_nnreal]
  rw [← eventually_atTop]
  filter_upwards [h η hη_pos] with n hn
  exact hn.trans hη_le

/-- Lemma 1 (probabilistic scale separation): if `Ȳ_n = O_P(n^(-1/2))` and `t_n / n → 0`
    with `t_n > 0` eventually, then `√(t_n) * Ȳ_n → 0` in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_sqrt_mul_of_bigO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ}
    (ht_pos : ∀ᶠ n in atTop, 0 < t n)
    (htn : Tendsto (fun n => t n / (n : ℝ)) atTop (𝓝 0))
    (hY : IsBigOInProb P Ybar (fun n => (n : ℝ) ^ (-(1 : ℝ) / 2))) :
    TendstoInMeasure P (fun n ω => √(t n) * Ybar n ω) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply ennreal_tendsto_zero_of_eventually_le
  intro η hη
  obtain ⟨M, hM, hM_ev⟩ := hY η hη
  have hsq : Tendsto (fun n => √(t n / (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => √(t n / (n : ℝ))) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htn
    rwa [Real.sqrt_zero] at h0
  have hsmall : ∀ᶠ n in atTop, √(t n / (n : ℝ)) < ε / M :=
    hsq.eventually (Iio_mem_nhds (div_pos hε hM))
  filter_upwards [ht_pos, hM_ev, hsmall, eventually_ge_atTop 1] with n htn_pos hPn hsm hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hsub : {ω | ε ≤ ‖√(t n) * Ybar n ω - 0‖} ⊆
      {ω | M * (n : ℝ) ^ (-(1 : ℝ) / 2) < |Ybar n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
    have hpow : (n : ℝ) ^ (-(1 : ℝ) / 2) = (√(n : ℝ))⁻¹ := by
      rw [neg_div, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
    rw [hpow]
    have hprod : √(t n) * (M * (√(n : ℝ))⁻¹) < ε := by
      have h1 : √(t n) * (√(n : ℝ))⁻¹ = √(t n / (n : ℝ)) := by
        rw [Real.sqrt_div htn_pos.le, div_eq_mul_inv]
      calc
        √(t n) * (M * (√(n : ℝ))⁻¹) = M * (√(t n) * (√(n : ℝ))⁻¹) := by ring
        _ = M * √(t n / (n : ℝ)) := by rw [h1]
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hsm hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have hsqrt_pos : 0 < √(t n) := Real.sqrt_pos.mpr htn_pos
    nlinarith
  exact (measure_mono hsub).trans hPn

/-- Uniform-in-`ybar` stability: if `estEmp(t_n, γ_n, ȳ_n) → L` for every deterministic
    sequence `(ȳ_n)` with `√(t_n) ȳ_n → 0`, then for every `ε > 0` there exist `δ > 0`
    and `N` such that `|√(t_n) y| < δ` implies `|estEmp(t_n, γ_n, y) - L| < ε` for all `n ≥ N`. -/
theorem uniform_estEmp_of_deterministic {t γ : ℕ → ℝ} {L : ℝ}
    (hdet : ∀ ybar : ℕ → ℝ,
      Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0) →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 L)) :
    ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : ℝ,
      |√(t n) * y| < δ → |estEmp (t n) (γ n) y - L| < ε := by
  classical
  intro ε hε
  by_contra hneg
  push Not at hneg
  have hex : ∀ k N : ℕ, ∃ n ≥ N, ∃ y : ℝ,
      |√(t n) * y| < 1 / ((k : ℝ) + 1) ∧ ε ≤ |estEmp (t n) (γ n) y - L| := by
    intro k N
    exact hneg (1 / ((k : ℝ) + 1)) (by positivity) N
  let step : ∀ k N : ℕ,
      {p : ℕ × ℝ // N ≤ p.1 ∧ |√(t p.1) * p.2| < 1 / ((k : ℝ) + 1) ∧
        ε ≤ |estEmp (t p.1) (γ p.1) p.2 - L|} := fun k N =>
    let n := Classical.choose (hex k N)
    let hn := Classical.choose_spec (hex k N)
    let y := Classical.choose hn.2
    let hy := Classical.choose_spec hn.2
    ⟨(n, y), hn.1, hy.1, hy.2⟩
  let seq : ℕ → ℕ × ℝ :=
    Nat.rec (step 0 0).val (fun k p => (step (k + 1) (p.1 + 1)).val)
  let φ : ℕ → ℕ := fun k => (seq k).1
  let yseq : ℕ → ℝ := fun k => (seq k).2
  have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k =>
    Nat.lt_of_succ_le (step (k + 1) ((seq k).1 + 1)).property.1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
  have hseq_small : ∀ k, |√(t (φ k)) * yseq k| < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact (step 0 0).property.2.1
    | succ k => exact (step (k + 1) ((seq k).1 + 1)).property.2.1
  have hseq_far : ∀ k, ε ≤ |estEmp (t (φ k)) (γ (φ k)) (yseq k) - L| := by
    intro k
    cases k with
    | zero => exact (step 0 0).property.2.2
    | succ k => exact (step (k + 1) ((seq k).1 + 1)).property.2.2
  let ybar : ℕ → ℝ := fun n =>
    if h : ∃ k, φ k = n then yseq (Classical.choose h) else 0
  have hybar_φ : ∀ k, ybar (φ k) = yseq k := by
    intro k
    have hexk : ∃ j, φ j = φ k := ⟨k, rfl⟩
    simp only [ybar, dite_eq_left hexk]
    have hEq : Classical.choose hexk = k := hφ_mono.injective (Classical.choose_spec hexk)
    rw [hEq]
  have hybar_tendsto : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    refine ⟨φ K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hexn : ∃ k, φ k = n
    · let k := Classical.choose hexn
      have hk_eq : φ k = n := Classical.choose_spec hexn
      have hKk : K ≤ k := hφ_mono.le_iff_le.mp (hk_eq.symm ▸ hn)
      have hval : ybar n = yseq k := by
        rw [← hk_eq, hybar_φ k]
      rw [hval, ← hk_eq]
      have h1 : |√(t (φ k)) * yseq k| < 1 / ((k : ℝ) + 1) := hseq_small k
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      linarith
    · simp only [ybar, dite_eq_right hexn, mul_zero, abs_zero]
      exact hr
  have hconv : Tendsto (fun k => estEmp (t (φ k)) (γ (φ k)) (yseq k)) atTop (𝓝 L) := by
    have h1 := (hdet ybar hybar_tendsto).comp hφ_mono.tendsto_atTop
    refine h1.congr (fun k => ?_)
    dsimp [Function.comp]
    rw [hybar_φ k]
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨K, hK⟩ := hconv ε hε
  have hlt := hK K le_rfl
  rw [Real.dist_eq] at hlt
  linarith [hseq_far K]

/-- Forward lift: if `√(t_n) * Ȳ_n →_P 0` and `estEmp(t_n, γ_n, ȳ_n) → L` for every
    deterministic `(ȳ_n)` with `√(t_n) ȳ_n → 0`, then `estEmp(t_n, γ_n, Ȳ_n) →_P L`. -/
theorem tendstoInMeasure_estEmp_of_deterministic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t γ : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ} {L : ℝ}
    (hY : TendstoInMeasure P (fun n ω => √(t n) * Ybar n ω) atTop (fun _ => (0 : ℝ)))
    (hdet : ∀ ybar : ℕ → ℝ,
      Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0) →
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 L)) :
    TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => L) := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := uniform_estEmp_of_deterministic hdet ε hε
  have hle : ∀ᶠ n in atTop,
      P {ω | ε ≤ ‖estEmp (t n) (γ n) (Ybar n ω) - L‖} ≤
      P {ω | δ ≤ ‖√(t n) * Ybar n ω - 0‖} := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sub_zero] at hω ⊢
    by_contra hlt
    push Not at hlt
    exact absurd (hN n hn (Ybar n ω) hlt) (not_lt.mpr hω)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ => bot_le) hle

/-- Converse realization extraction: on any probability space `[IsProbabilityMeasure P]`,
    if `√(t_n) * Ȳ_n →_P 0` and `estEmp(t_n, γ_n, Ȳ_n) →_P L`, then there exists a
    deterministic sequence `(ȳ_n)` with `√(t_n) ȳ_n → 0` and
    `estEmp(t_n, γ_n, ȳ_n) → L`. -/
theorem deterministic_witness_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {t γ : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ} {L : ℝ}
    (hY : TendstoInMeasure P (fun n ω => √(t n) * Ybar n ω) atTop (fun _ => (0 : ℝ)))
    (hE : TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => L)) :
    ∃ ybar : ℕ → ℝ,
      Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0) ∧
      Tendsto (fun n => estEmp (t n) (γ n) (ybar n)) atTop (𝓝 L) := by
  classical
  rw [tendstoInMeasure_iff_norm] at hY hE
  have hhalf_pos : (0 : ENNReal) < (1 / 2 : ENNReal) := by norm_num
  have hNk : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ ω : Ω, |√(t n) * Ybar n ω| < 1 / ((k : ℝ) + 1) ∧
               |estEmp (t n) (γ n) (Ybar n ω) - L| < 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 := (hY (1 / ((k : ℝ) + 1)) (by positivity)).eventually (Iio_mem_nhds hhalf_pos)
    have h2 := (hE (1 / ((k : ℝ) + 1)) (by positivity)).eventually (Iio_mem_nhds hhalf_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hA, hB⟩ := hN n hn
    let A : Set Ω := {ω | 1 / ((k : ℝ) + 1) ≤ ‖√(t n) * Ybar n ω - 0‖}
    let B : Set Ω := {ω | 1 / ((k : ℝ) + 1) ≤ ‖estEmp (t n) (γ n) (Ybar n ω) - L‖}
    have hAB_lt : P (A ∪ B) < 1 := by
      calc
        P (A ∪ B) ≤ P A + P B := measure_union_le A B
        _ < (1 / 2 : ENNReal) + (1 / 2 : ENNReal) := ENNReal.add_lt_add hA hB
        _ = 1 := ENNReal.add_halves 1
    have hne : (A ∪ B)ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      rw [hempty, measure_univ] at hAB_lt
      exact lt_irrefl 1 hAB_lt
    obtain ⟨ω, hω⟩ := hne
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    refine ⟨ω, ?_, ?_⟩
    · have := hω.1
      simp only [A, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, not_le] at this
      exact this
    · have := hω.2
      simp only [B, Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at this
      exact this
  let M0 : ℕ → ℕ := fun k => Classical.choose (hNk k)
  have hM0_spec : ∀ k n, M0 k ≤ n →
      ∃ ω : Ω, |√(t n) * Ybar n ω| < 1 / ((k : ℝ) + 1) ∧
               |estEmp (t n) (γ n) (Ybar n ω) - L| < 1 / ((k : ℝ) + 1) :=
    fun k => Classical.choose_spec (hNk k)
  let M : ℕ → ℕ :=
    Nat.rec (M0 0) (fun k m => max (m + 1) (M0 (k + 1)))
  have hM_ge : ∀ k, M0 k ≤ M k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let kset : ℕ → Finset ℕ := fun n =>
    @Finset.filter ℕ (fun k => M k ≤ n) (fun k => Nat.decLe (M k) n) (Finset.range (n + 1))
  have hkset_mem : ∀ n k, k ∈ kset n ↔ k < n + 1 ∧ M k ≤ n := fun n k => by
    simp [kset]
  let ybar : ℕ → ℝ := fun n =>
    if h : (kset n).Nonempty then
      let k := (kset n).max' h
      have hkn : M0 k ≤ n := (hM_ge k).trans ((hkset_mem n k).mp ((kset n).max'_mem h)).2
      Ybar n (Classical.choose (hM0_spec k n hkn))
    else 0
  have hbound : ∀ K : ℕ, ∀ n ≥ max (M K) K,
      |√(t n) * ybar n| < 1 / ((K : ℝ) + 1) ∧
      |estEmp (t n) (γ n) (ybar n) - L| < 1 / ((K : ℝ) + 1) := by
    intro K n hn
    have hK_mem : K ∈ kset n :=
      (hkset_mem n K).mpr ⟨Nat.lt_succ_of_le (le_of_max_le_right hn), le_of_max_le_left hn⟩
    have hne : (kset n).Nonempty := ⟨K, hK_mem⟩
    let k := (kset n).max' hne
    have hKk : K ≤ k := Finset.le_max' (kset n) K hK_mem
    have hkn : M0 k ≤ n := (hM_ge k).trans ((hkset_mem n k).mp ((kset n).max'_mem hne)).2
    have hspec := Classical.choose_spec (hM0_spec k n hkn)
    have hyval : ybar n = Ybar n (Classical.choose (hM0_spec k n hkn)) := by
      simp only [ybar, dite_eq_left hne]
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
    rw [hyval]
    exact ⟨lt_of_lt_of_le hspec.1 hinv, lt_of_lt_of_le hspec.2 hinv⟩
  refine ⟨ybar, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    refine ⟨max (M K) K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hbound K n hn).1.trans hK
  · rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    refine ⟨max (M K) K, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hbound K n hn).2.trans hK

/-! ### Unconditional End-to-End Theorem 1 in Probability for the Concrete Estimator `estEmp` -/

/-- **Unconditional MAIS-O69 Theorem 1 (In Probability, All Five Regimes)**:
    For the concrete empirical posterior expectation estimator
    `estEmp(t_n, γ_n, Ȳ_n) = N_emp(t_n, γ_n, Ȳ_n, Θ) / Z_emp(t_n, γ_n, Ȳ_n, Θ)`
    on any probability space `[IsProbabilityMeasure P]` with `Ȳ_n = O_P(n^(-1/2))`,
    `t_n → +∞`, `γ_n → +∞`, and `t_n / n → 0`:
    1. **Sharp Gaussian-localization window (`↔`)**:
       `estEmp(t_n, γ_n, Ȳ_n) →_P 1/2  ↔  γ_n / t_n → 0  ∧  D_n → +∞`.
    2. **Leakage transition (`D_n → s ∈ ℝ`)**:
       `estEmp(t_n, γ_n, Ȳ_n) →_P (2 + R_s) / (4 (1 + R_s))`.
    3. **Origin dominance (`D_n → -∞`)**:
       `estEmp(t_n, γ_n, Ȳ_n) →_P 1/4`.
    4. **Comparable pinning (`γ_n / t_n → c ∈ (0, ∞)`)**:
       `estEmp(t_n, γ_n, Ȳ_n) →_P 1 / (2 (1 + c))`.
    5. **Over-localized (`γ_n / t_n → +∞`)**:
       `estEmp(t_n, γ_n, Ȳ_n) →_P 0`.

    Requires ZERO abstract `EstimatorAsymptotics` hypotheses. -/
theorem mais_o69_theorem_1_in_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {t γ : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (htn : Tendsto (fun n => t n / (n : ℝ)) atTop (𝓝 0))
    (hY : IsBigOInProb P Ybar (fun n => (n : ℝ) ^ (-(1 : ℝ) / 2))) :
    -- (1) Sharp localization window (`↔`)
    (TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (1 / 2 : ℝ)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop) ∧
    -- (2) Leakage transition limit `(2 + R_s) / (4(1 + R_s))`
    (∀ s : ℝ, Tendsto (D_seq t γ) atTop (𝓝 s) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop
        (fun _ => transitionLimit s)) ∧
    -- (3) Origin-dominance limit `1/4`
    (Tendsto (D_seq t γ) atTop atBot →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (1 / 4 : ℝ))) ∧
    -- (4) Comparable-pin limit `1 / (2(1 + c))`
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / t n) atTop (𝓝 c) →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop
        (fun _ => 1 / (2 * (1 + c)))) ∧
    -- (5) Over-localized limit `0`
    (Tendsto (fun n => γ n / t n) atTop atTop →
      TendstoInMeasure P (fun n ω => estEmp (t n) (γ n) (Ybar n ω)) atTop (fun _ => (0 : ℝ))) := by
  have hY0 : TendstoInMeasure P (fun n ω => √(t n) * Ybar n ω) atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_sqrt_mul_of_bigO (ht.eventually_gt_atTop 0) htn hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hE
      obtain ⟨ybar, hy, hest⟩ := deterministic_witness_of_tendstoInMeasure hY0 hE
      exact (theorem_1_sharp_window_iff ht hγ
        (estEmp_satisfies_EstimatorAsymptotics ht hγ hy)).mp hest
    · intro hwin
      exact tendstoInMeasure_estEmp_of_deterministic hY0 fun ybar hy =>
        (theorem_1_sharp_window_iff ht hγ
          (estEmp_satisfies_EstimatorAsymptotics ht hγ hy)).mpr hwin
  · intro s hD
    exact tendstoInMeasure_estEmp_of_deterministic hY0 fun ybar hy =>
      theorem_1_leakage_transition ht (estEmp_satisfies_EstimatorAsymptotics ht hγ hy) hD
  · intro hD
    exact tendstoInMeasure_estEmp_of_deterministic hY0 fun ybar hy =>
      theorem_1_origin_dominance ht hγ (estEmp_satisfies_EstimatorAsymptotics ht hγ hy) hD
  · intro c hc hrat
    exact tendstoInMeasure_estEmp_of_deterministic hY0 fun ybar hy =>
      theorem_1_comparable_pin (estEmp_satisfies_EstimatorAsymptotics ht hγ hy) hc hrat
  · intro hrat
    exact tendstoInMeasure_estEmp_of_deterministic hY0 fun ybar hy =>
      theorem_1_overlocalized (estEmp_satisfies_EstimatorAsymptotics ht hγ hy) hrat

/-! ### Canonical Inverse-Temperature Schedule `t_n = n / log n` -/

/-- Canonical inverse temperature schedule `t_n = n / log n` from MAIS-O69. -/
def canonicalTemp (n : ℕ) : ℝ := (n : ℝ) / Real.log (n : ℝ)

/-- `canonicalTemp n = n / log n → +∞`. -/
theorem canonicalTemp_tendsto_atTop : Tendsto canonicalTemp atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    have h1 := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog hpos)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    simp [inv_div]
  exact hinv.comp tendsto_natCast_atTop_atTop

/-- `canonicalTemp n / n = 1 / log n → 0`. -/
theorem canonicalTemp_div_n_tendsto_zero :
    Tendsto (fun n => canonicalTemp n / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [canonicalTemp]
  rw [div_div, mul_comm, ← div_div, div_self hn_pos.ne', one_div]

/-- **Canonical Corollary (`t_n = n / log n`)**:
    Instantiates `mais_o69_theorem_1_in_probability` directly at the exact inverse
    temperature `t_n = n / log n` from MAIS-O69. -/
theorem mais_o69_theorem_1_canonical_temp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → ℝ} {Ybar : ℕ → Ω → ℝ}
    (hγ : Tendsto γ atTop atTop)
    (hY : IsBigOInProb P Ybar (fun n => (n : ℝ) ^ (-(1 : ℝ) / 2))) :
    (TendstoInMeasure P (fun n ω => estEmp (canonicalTemp n) (γ n) (Ybar n ω)) atTop
        (fun _ => (1 / 2 : ℝ)) ↔
      Tendsto (fun n => γ n / canonicalTemp n) atTop (𝓝 0) ∧
        Tendsto (D_seq canonicalTemp γ) atTop atTop) ∧
    (∀ s : ℝ, Tendsto (D_seq canonicalTemp γ) atTop (𝓝 s) →
      TendstoInMeasure P (fun n ω => estEmp (canonicalTemp n) (γ n) (Ybar n ω)) atTop
        (fun _ => transitionLimit s)) ∧
    (Tendsto (D_seq canonicalTemp γ) atTop atBot →
      TendstoInMeasure P (fun n ω => estEmp (canonicalTemp n) (γ n) (Ybar n ω)) atTop
        (fun _ => (1 / 4 : ℝ))) ∧
    (∀ {c : ℝ}, 0 < c → Tendsto (fun n => γ n / canonicalTemp n) atTop (𝓝 c) →
      TendstoInMeasure P (fun n ω => estEmp (canonicalTemp n) (γ n) (Ybar n ω)) atTop
        (fun _ => 1 / (2 * (1 + c)))) ∧
    (Tendsto (fun n => γ n / canonicalTemp n) atTop atTop →
      TendstoInMeasure P (fun n ω => estEmp (canonicalTemp n) (γ n) (Ybar n ω)) atTop
        (fun _ => (0 : ℝ))) :=
  mais_o69_theorem_1_in_probability canonicalTemp_tendsto_atTop hγ
    canonicalTemp_div_n_tendsto_zero hY

end

end MAIS.O69
