import MAIS.O69.LaplaceIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-!
# MAIS-O69 (`MAIS-A6 Problem 6.1`): Sharp Localization Window & All Five Regimes

## Contents
Formalizes Sections 4, 5, and 6 of `MAIS-O69-candidate-solution.pdf`:
1. Exact definitions of `D_seq`, `B_seq`, `R_trans`, `transitionLimit`, and Eq. (11)
   algebraic conversion `ratio_eq_exp_B` and `chart_ratio_eq_ratioCoeff_exp_B`.
2. Exact asymptotic bridges:
   - `transition_ratio_tendsto`: `D_n → s` implies `Z_O^model / Z_L^quad → R_s = 2^(-13/4) Γ(1/4) e^(-s/2)`.
   - `B_tendsto_atTop_of_D_and_O_log`: `D_n → +∞` and `γ_n = O(log t_n)` imply `B_n → +∞`.
   - `D_tendsto_atBot_implies_O_log_and_B_atBot`: `D_n → -∞` implies `γ_n = O(log t_n)` and `B_n → -∞`.
   - `uniform_suppression_tendsto_zero`: `γ_n / log t_n → +∞` and `γ_n / t_n → 0` imply
     `t_n^C * exp(-γ_n * (1/2 - (7/8)(γ_n / t_n)^(1/7))) → 0` for every fixed `C`.
3. Complete **Theorem 1** on the `EstimatorAsymptotics` interface:
   - `theorem_1_leakage_transition` (`→ (2 + R_s) / (4(1 + R_s))`)
   - `theorem_1_origin_dominance` (`→ 1/4`, under `ht`, `hγ : Tendsto γ atTop atTop`, `D_n → -∞`)
   - `theorem_1_comparable_pin` (`→ 1 / (2(1 + c))`)
   - `theorem_1_overlocalized` (`→ 0`)
   - `theorem_1_sharp_window_iff` (`est → 1/2 ↔ γ_n / t_n → 0 ∧ D_n → +∞`).
-/

namespace MAIS.O69

open Real Filter Topology

noncomputable section

/-! ### 1. Core Sequences, Constants, and Exact Algebra -/

/-- Logarithmic-window offset `D_n = γ_n - (1/2) log t_n - log log t_n`. -/
def D_seq (t γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ n - (1 / 2) * log (t n) - log (log (t n))

/-- Auxiliary ratio exponent `B_n = γ_n - (1/2) log t_n - log γ_n`. -/
def B_seq (t γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ n - (1 / 2) * log (t n) - log (γ n)

/-- Leading constant `2^(-11/4) Γ(1/4)` in Eq. (10)–(11). -/
def ratioCoeff : ℝ :=
  (2 : ℝ) ^ (-(11 : ℝ) / 4) * Gamma (1 / 4)

/-- Transition ratio `R_s = 2^(-13/4) Γ(1/4) e^(-s/2)`. -/
def R_trans (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(13 : ℝ) / 4) * Gamma (1 / 4) * exp (-s / 2)

/-- Transitional estimator limit `(2 + R_s) / (4 (1 + R_s))`. -/
def transitionLimit (s : ℝ) : ℝ :=
  (2 + R_trans s) / (4 * (1 + R_trans s))

lemma ratioCoeff_pos : 0 < ratioCoeff := by
  unfold ratioCoeff
  have hG : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  positivity

lemma R_trans_pos (s : ℝ) : 0 < R_trans s := by
  unfold R_trans
  have hG : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  positivity

lemma transitionLimit_eq_mixture (s : ℝ) :
    transitionLimit s = (1 / 2 + R_trans s * (1 / 4)) / (1 + R_trans s) := by
  unfold transitionLimit
  have hden : 1 + R_trans s ≠ 0 := by linarith [R_trans_pos s]
  field_simp [hden]
  ring

lemma transitionLimit_bounds (s : ℝ) :
    1 / 4 < transitionLimit s ∧ transitionLimit s < 1 / 2 := by
  have hR : 0 < R_trans s := R_trans_pos s
  unfold transitionLimit
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

lemma B_eq_D_add (t γ : ℕ → ℝ) (n : ℕ) :
    B_seq t γ n = D_seq t γ n + log (log (t n)) - log (γ n) := by
  unfold B_seq D_seq
  ring

/-- **Eq. (11) Exact Algebraic Conversion**:
    `ratioCoeff * e^(-γ/2) * t^(1/4) * γ^(1/2) = ratioCoeff * exp(-(γ - (1/2) log t - log γ) / 2)`. -/
theorem ratio_eq_exp_B {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    ratioCoeff * exp (-γ / 2) * t ^ ((1 : ℝ) / 4) * γ ^ ((1 : ℝ) / 2) =
      ratioCoeff * exp (-(γ - (1 / 2) * log t - log γ) / 2) := by
  rw [rpow_def_of_pos ht, rpow_def_of_pos hγ]
  have hexp : exp (-γ / 2) * exp (log t * (1 / 4)) * exp (log γ * (1 / 2)) =
      exp (-(γ - (1 / 2) * log t - log γ) / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  calc
    ratioCoeff * exp (-γ / 2) * exp (log t * (1 / 4)) * exp (log γ * (1 / 2))
      = ratioCoeff * (exp (-γ / 2) * exp (log t * (1 / 4)) * exp (log γ * (1 / 2))) := by ring
    _ = ratioCoeff * exp (-(γ - (1 / 2) * log t - log γ) / 2) := by rw [hexp]

/-- **Eq. (10)–(11) Bridge**: Directly links the exact model integral ratio `chart_ratio_exact`
    from `LaplaceIntegrals` to `ratioCoeff * exp(-B / 2) * √(1 + γ / t)`. -/
theorem chart_ratio_eq_ratioCoeff_exp_B {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    originModelZ t γ / lineModelZ t γ =
      ratioCoeff * exp (-(γ - (1 / 2) * log t - log γ) / 2) * √(1 + γ / t) := by
  rw [chart_ratio_exact ht hγ]
  have h := ratio_eq_exp_B ht hγ
  unfold ratioCoeff at h ⊢
  rw [h]

/-! ### 2. Asymptotic Bridges Between `D_n`, `B_n`, and `R_s` -/

/-- Helper: `log (log x) / log x → 0` as `x → +∞`. -/
lemma tendsto_log_log_div_log :
    Tendsto (fun x : ℝ => log (log x) / log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
    simpa [rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp Real.tendsto_log_atTop

/-- Helper: at the leakage transition `D_n → s`, `γ_n / log t_n → 1 / 2`. -/
lemma gamma_div_log_tendsto_half {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) {s : ℝ} (hD : Tendsto (D_seq t γ) atTop (𝓝 s)) :
    Tendsto (fun n => γ n / log (t n)) atTop (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hloglog : Tendsto (fun n => log (log (t n)) / log (t n)) atTop (𝓝 0) :=
    tendsto_log_log_div_log.comp ht
  have hDdiv : Tendsto (fun n => D_seq t γ n / log (t n)) atTop (𝓝 0) := by
    simpa using hD.div_atTop hlog
  have heq : (fun n => γ n / log (t n)) =ᶠ[atTop]
      (fun n => (1 / 2 : ℝ) + log (log (t n)) / log (t n) + D_seq t γ n / log (t n)) := by
    filter_upwards [hlog.eventually_gt_atTop 0] with n hln
    unfold D_seq
    field_simp [hln.ne']
    ring
  refine Tendsto.congr' heq.symm ?_
  have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hloglog |>.add hDdiv
  simpa using hsum

/-- **Transition Ratio Limit (Section 4)**: if `t_n → +∞` and `D_n → s`, then
    `ratioCoeff * exp (-B_n / 2) → R_s = 2^(-13/4) Γ(1/4) e^(-s/2)`. -/
theorem transition_ratio_tendsto {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) {s : ℝ} (hD : Tendsto (D_seq t γ) atTop (𝓝 s)) :
    Tendsto (fun n => ratioCoeff * exp (-B_seq t γ n / 2)) atTop (𝓝 (R_trans s)) := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hq : Tendsto (fun n => γ n / log (t n)) atTop (𝓝 (1 / 2)) :=
    gamma_div_log_tendsto_half ht hD
  have hlogq : Tendsto (fun n => log (γ n / log (t n))) atTop (𝓝 (log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hq
  have hB : Tendsto (fun n => B_seq t γ n) atTop (𝓝 (s - log (1 / 2))) := by
    have heq : (fun n => B_seq t γ n) =ᶠ[atTop]
        (fun n => D_seq t γ n - log (γ n / log (t n))) := by
      filter_upwards [hlog.eventually_gt_atTop 0,
        hq.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hln hqn
      have hγn : 0 < γ n := by
        have := mul_pos hqn hln
        rwa [div_mul_cancel₀ _ hln.ne'] at this
      rw [B_eq_D_add, log_div hγn.ne' hln.ne']
      ring
    exact Tendsto.congr' heq.symm (hD.sub hlogq)
  have hexp : Tendsto (fun n => exp (-B_seq t γ n / 2)) atTop
      (𝓝 (exp (-(s - log (1 / 2)) / 2))) := by
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    exact (hB.neg).div_const 2
  have hmul : Tendsto (fun n => ratioCoeff * exp (-B_seq t γ n / 2)) atTop
      (𝓝 (ratioCoeff * exp (-(s - log (1 / 2)) / 2))) :=
    tendsto_const_nhds.mul hexp
  have hconst : ratioCoeff * exp (-(s - log (1 / 2)) / 2) = R_trans s := by
    unfold ratioCoeff R_trans
    have hsplit : -(s - log (1 / 2)) / 2 = -s / 2 + (1 / 2) * log (1 / 2) := by ring
    rw [hsplit, exp_add]
    have hhalf : exp ((1 / 2) * log (1 / 2)) = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [mul_comm, ← rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div,
        inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_div]
      congr 1; norm_num
    rw [hhalf]
    have h2 : (2 : ℝ) ^ (-(11 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ (-(13 : ℝ) / 4) := by
      rw [← rpow_add (by norm_num)]
      norm_num
    calc
      (2 : ℝ) ^ (-(11 : ℝ) / 4) * Gamma (1 / 4) * (exp (-s / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2))
        = ((2 : ℝ) ^ (-(11 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) * Gamma (1 / 4) * exp (-s / 2) := by
            ring
      _ = (2 : ℝ) ^ (-(13 : ℝ) / 4) * Gamma (1 / 4) * exp (-s / 2) := by rw [h2]
  rwa [hconst] at hmul

/-- **Section 6 Sufficiency (Logarithmic Case)**: if `t_n → +∞`, `D_n → +∞`, and
    `γ_n ≤ C * log t_n` eventually (with `C > 0`), then `B_n → +∞`. -/
theorem B_tendsto_atTop_of_D_and_O_log {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hD : Tendsto (D_seq t γ) atTop atTop)
    {C : ℝ} (hC : 0 < C) (hO : ∀ᶠ n in atTop, γ n ≤ C * log (t n)) :
    Tendsto (B_seq t γ) atTop atTop := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hloglog : Tendsto (fun n => log (log (t n))) atTop atTop := Real.tendsto_log_atTop.comp hlog
  have hD0 : ∀ᶠ n in atTop, 0 ≤ D_seq t γ n := hD.eventually_ge_atTop 0
  have hge : ∀ᶠ n in atTop, D_seq t γ n - log C ≤ B_seq t γ n := by
    filter_upwards [hlog.eventually_gt_atTop 0, hloglog.eventually_gt_atTop 0, hD0, hO]
      with n hln hlln hDn hOn
    have hγpos : 0 < γ n := by
      unfold D_seq at hDn
      linarith
    have hlogγ : log (γ n) ≤ log C + log (log (t n)) := by
      calc
        log (γ n) ≤ log (C * log (t n)) := log_le_log hγpos hOn
        _ = log C + log (log (t n)) := log_mul hC.ne' hln.ne'
    rw [B_eq_D_add]
    linarith
  exact tendsto_atTop_mono' atTop hge (hD.atTop_add tendsto_const_nhds)

/-- **Section 6 Origin Dominance**: if `t_n → +∞`, `γ_n → +∞`, and `D_n → -∞`, then
    `γ_n = O(log t_n)` eventually AND `B_n → -∞`. -/
theorem D_tendsto_atBot_implies_O_log_and_B_atBot {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hD : Tendsto (D_seq t γ) atTop atBot) :
    (∀ᶠ n in atTop, γ n ≤ log (t n)) ∧ Tendsto (B_seq t γ) atTop atBot := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hloglog_div : Tendsto (fun n => log (log (t n)) / log (t n)) atTop (𝓝 0) :=
    tendsto_log_log_div_log.comp ht
  have hO : ∀ᶠ n in atTop, γ n ≤ log (t n) := by
    filter_upwards [hlog.eventually_gt_atTop 1,
      hloglog_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hD.eventually_le_atBot 0] with n hln hdiv hDn
    have hll : log (log (t n)) < (1 / 2) * log (t n) := by
      have := (div_lt_iff₀ (by linarith : 0 < log (t n))).mp hdiv
      linarith
    unfold D_seq at hDn
    linarith
  refine ⟨hO, ?_⟩
  rw [tendsto_atBot]
  intro M
  filter_upwards [hlog.eventually_gt_atTop 4, hγ.eventually_gt_atTop 1,
    hD.eventually_le_atBot (M - log 4),
    hlog.eventually_gt_atTop (4 * (-M))] with n hln hγn hDn hlnM
  by_cases hbig : (1 / 4 : ℝ) * log (t n) ≤ γ n
  · have hlog_le : log (log (t n)) - log (γ n) ≤ log 4 := by
      have h1 : log ((1 / 4 : ℝ) * log (t n)) ≤ log (γ n) :=
        log_le_log (by linarith) hbig
      rw [log_mul (by norm_num) (by linarith)] at h1
      have h14 : log (1 / 4 : ℝ) = -log 4 := by rw [one_div, log_inv]
      linarith
    rw [B_eq_D_add]
    linarith
  · push Not at hbig
    have hlogγ_pos : 0 < log (γ n) := log_pos hγn
    unfold B_seq
    linarith

/-- **Section 5 Uniform Suppression Limit**: if `t_n → +∞`, `γ_n / log t_n → +∞`, and
    `γ_n / t_n → 0`, then for every fixed `C : ℝ`,
    `t_n^C * exp(-γ_n * (1/2 - (7/8) * (γ_n / t_n)^(1/7))) → 0`. -/
theorem uniform_suppression_tendsto_zero {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hγ_log : Tendsto (fun n => γ n / log (t n)) atTop atTop)
    (hγ_t : Tendsto (fun n => γ n / t n) atTop (𝓝 0))
    (C : ℝ) :
    Tendsto (fun n => (t n) ^ C *
      exp (-(γ n) * (1 / 2 - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7)))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hrpow : Tendsto (fun n => (γ n / t n) ^ ((1 : ℝ) / 7)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 7)) 0 :=
      Real.continuousAt_rpow_const 0 ((1 : ℝ) / 7) (Or.inr (by norm_num))
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 7) ≠ 0)] using hcont.tendsto.comp hγ_t
  have hcoef : Tendsto (fun n => (1 / 2 : ℝ) - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7))
      atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((tendsto_const_nhds (x := (7 / 8 : ℝ))).mul hrpow)
    simpa using this
  have hexp_atBot : Tendsto (fun n => C * log (t n) -
      γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7))) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    filter_upwards [hlog.eventually_gt_atTop 1,
      hcoef.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
      hγ_log.eventually_gt_atTop (4 * (|C| + |M| + 1))] with n hln hcn hgn
    have hγ_ge : 4 * (|C| + |M| + 1) * log (t n) < γ n :=
      (lt_div_iff₀ (by linarith : 0 < log (t n))).mp hgn
    have hγ_pos : 0 < γ n := by
      have : 0 < 4 * (|C| + |M| + 1) * log (t n) := by positivity
      linarith
    have hprod : (1 / 4 : ℝ) * γ n ≤ γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7)) := by
      nlinarith
    have hClog : C * log (t n) ≤ |C| * log (t n) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    have hMlog : |M| * 1 ≤ |M| * log (t n) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
    have hnegM : -|M| ≤ M := neg_abs_le M
    linarith
  have heq : (fun n => (t n) ^ C *
      exp (-(γ n) * (1 / 2 - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7)))) =ᶠ[atTop]
      (fun n => exp (C * log (t n) -
        γ n * (1 / 2 - (7 / 8 : ℝ) * (γ n / t n) ^ ((1 : ℝ) / 7)))) := by
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [rpow_def_of_pos htn, ← exp_add]
    congr 1; ring
  exact Tendsto.congr' heq.symm (Real.tendsto_exp_atBot.comp hexp_atBot)

/-! ### 3. Theorem 1: Sharp Localization Window & All Five Regimes (Section 6) -/

/-- Interface capturing the chart-exhaustion Laplace asymptotics (Sections 3–5) along
    subsequences of `(t_n, γ_n)` for an estimator sequence `est : ℕ → ℝ`. -/
structure EstimatorAsymptotics (t γ est : ℕ → ℝ) : Prop where
  /-- Eqs. (9) & (11): along any subsequence with `γ = O(log t)`, `est` is given by the
      origin-vs-line mixture `(1/2 + r/4)/(1 + r)` with `r ~ ratioCoeff * exp(-B/2)`. -/
  log_regime : ∀ (φ : ℕ → ℕ), StrictMono φ →
    (∃ C > 0, ∀ᶠ k in atTop, γ (φ k) ≤ C * log (t (φ k))) →
    ∃ r : ℕ → ℝ, (∀ᶠ k in atTop, 0 < r k) ∧
      Tendsto (fun k => r k / (ratioCoeff * exp (-B_seq t γ (φ k) / 2))) atTop (𝓝 1) ∧
      Tendsto (fun k => est (φ k) - (1 / 2 + r k * (1 / 4)) / (1 + r k)) atTop (𝓝 0)
  /-- Section 5 (Eqs. 12–13): when `γ / log t → +∞` and `γ / t → 0`, the line chart
      dominates uniformly and `est → 1 / 2`. -/
  uniform_suppression_regime : ∀ (φ : ℕ → ℕ), StrictMono φ →
    Tendsto (fun k => γ (φ k) / log (t (φ k))) atTop atTop →
    Tendsto (fun k => γ (φ k) / t (φ k)) atTop (𝓝 0) →
    Tendsto (fun k => est (φ k)) atTop (𝓝 (1 / 2))
  /-- Section 5 + Eq. (5): when `γ / t → c ∈ (0, ∞)`, `est → 1 / (2 (1 + c))`. -/
  comparable_regime : ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ {c : ℝ}, 0 < c →
    Tendsto (fun k => γ (φ k) / t (φ k)) atTop (𝓝 c) →
    Tendsto (fun k => est (φ k)) atTop (𝓝 (1 / (2 * (1 + c))))
  /-- Section 5 + Eq. (5): when `γ / t → +∞`, `est → 0`. -/
  overlocalized_regime : ∀ (φ : ℕ → ℕ), StrictMono φ →
    Tendsto (fun k => γ (φ k) / t (φ k)) atTop atTop →
    Tendsto (fun k => est (φ k)) atTop (𝓝 0)

/-- Helper: if `r_k → R` with `R ≥ 0`, then `(1/2 + r_k / 4) / (1 + r_k) → (1/2 + R/4) / (1 + R)`. -/
lemma mixture_tendsto_of_ratio {r : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun k => (1 / 2 + r k * (1 / 4)) / (1 + r k)) atTop
      (𝓝 ((1 / 2 + R * (1 / 4)) / (1 + R))) := by
  have hnum : Tendsto (fun k => (1 / 2 : ℝ) + r k * (1 / 4)) atTop (𝓝 (1 / 2 + R * (1 / 4))) :=
    tendsto_const_nhds.add (hr.mul tendsto_const_nhds)
  have hden : Tendsto (fun k => (1 : ℝ) + r k) atTop (𝓝 (1 + R)) :=
    tendsto_const_nhds.add hr
  exact hnum.div hden (by linarith)

/-- Helper: if `r_k → +∞`, then `(1/2 + r_k / 4) / (1 + r_k) → 1 / 4`. -/
lemma mixture_tendsto_quarter_of_atTop {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k => (1 / 2 + r k * (1 / 4)) / (1 + r k)) atTop (𝓝 (1 / 4)) := by
  have hinv : Tendsto (fun k => (r k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have heq : (fun k => (1 / 2 + r k * (1 / 4)) / (1 + r k)) =ᶠ[atTop]
      (fun k => ((1 / 2 : ℝ) * (r k)⁻¹ + 1 / 4) / ((r k)⁻¹ + 1)) := by
    filter_upwards [hr.eventually_gt_atTop 0] with k hk
    field_simp [hk.ne']
  refine Tendsto.congr' heq.symm ?_
  have hnum : Tendsto (fun k => (1 / 2 : ℝ) * (r k)⁻¹ + 1 / 4) atTop (𝓝 ((1 / 2) * 0 + 1 / 4)) :=
    (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
  have hden : Tendsto (fun k => (r k)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
    hinv.add tendsto_const_nhds
  have hq := hnum.div hden (by norm_num)
  simpa [Pi.div_def] using hq

/-- **Theorem 1 (Leakage Transition)**: at `D_n → s`, `est_n → (2 + R_s) / (4 (1 + R_s))`. -/
theorem theorem_1_leakage_transition {t γ est : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hA : EstimatorAsymptotics t γ est)
    {s : ℝ} (hD : Tendsto (D_seq t γ) atTop (𝓝 s)) :
    Tendsto est atTop (𝓝 (transitionLimit s)) := by
  have hlog : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hq : Tendsto (fun n => γ n / log (t n)) atTop (𝓝 (1 / 2)) :=
    gamma_div_log_tendsto_half ht hD
  have hO : ∃ C > 0, ∀ᶠ n in atTop, γ n ≤ C * log (t n) := by
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hlog.eventually_gt_atTop 0,
      hq.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hln hqn
    have := (div_lt_iff₀ hln).mp hqn
    linarith
  obtain ⟨r, _, hrr, hest⟩ := hA.log_regime id strictMono_id hO
  have hbase := transition_ratio_tendsto ht hD
  have hr : Tendsto r atTop (𝓝 (R_trans s)) := by
    have heq : r =ᶠ[atTop]
        (fun n => (r n / (ratioCoeff * exp (-B_seq t γ n / 2))) *
          (ratioCoeff * exp (-B_seq t γ n / 2))) := by
      filter_upwards with n
      have hpos : ratioCoeff * exp (-B_seq t γ n / 2) ≠ 0 :=
        (mul_pos ratioCoeff_pos (exp_pos _)).ne'
      exact (div_mul_cancel₀ (r n) hpos).symm
    refine Tendsto.congr' heq.symm ?_
    simpa using hrr.mul hbase
  have hmix := mixture_tendsto_of_ratio (R_trans_pos s).le hr
  rw [← transitionLimit_eq_mixture s] at hmix
  have hsum := hest.add hmix
  simpa using hsum

/-- **Theorem 1 (Origin Dominance)**: if `D_n → -∞`, then `est_n → 1 / 4`. -/
theorem theorem_1_origin_dominance {t γ est : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hA : EstimatorAsymptotics t γ est)
    (hD : Tendsto (D_seq t γ) atTop atBot) :
    Tendsto est atTop (𝓝 (1 / 4)) := by
  obtain ⟨hO, hB⟩ := D_tendsto_atBot_implies_O_log_and_B_atBot ht hγ hD
  obtain ⟨r, _, hrr, hest⟩ := hA.log_regime id strictMono_id ⟨1, by norm_num, by simpa using hO⟩
  have hbase : Tendsto (fun n => ratioCoeff * exp (-B_seq t γ n / 2)) atTop atTop := by
    have hnegB : Tendsto (fun n => -B_seq t γ n / 2) atTop atTop :=
      (tendsto_neg_atBot_atTop.comp hB).atTop_div_const (by norm_num)
    exact (Real.tendsto_exp_atTop.comp hnegB).const_mul_atTop ratioCoeff_pos
  have hr : Tendsto r atTop atTop := by
    have hge : ∀ᶠ n in atTop, (1 / 2 : ℝ) * (ratioCoeff * exp (-B_seq t γ n / 2)) ≤ r n := by
      filter_upwards [hrr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n h1
      have hpos : 0 < ratioCoeff * exp (-B_seq t γ n / 2) := mul_pos ratioCoeff_pos (exp_pos _)
      have := (lt_div_iff₀ hpos).mp h1
      linarith
    exact tendsto_atTop_mono' atTop hge (hbase.const_mul_atTop (by norm_num))
  have hmix := mixture_tendsto_quarter_of_atTop hr
  simpa using hest.add hmix

/-- **Theorem 1 (Comparable Pin)**: if `γ_n / t_n → c ∈ (0, ∞)`, then `est_n → 1 / (2 (1 + c))`. -/
theorem theorem_1_comparable_pin {t γ est : ℕ → ℝ}
    (hA : EstimatorAsymptotics t γ est) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => γ n / t n) atTop (𝓝 c)) :
    Tendsto est atTop (𝓝 (1 / (2 * (1 + c)))) :=
  hA.comparable_regime id strictMono_id hc h

/-- **Theorem 1 (Over-Localized Pin)**: if `γ_n / t_n → +∞`, then `est_n → 0`. -/
theorem theorem_1_overlocalized {t γ est : ℕ → ℝ}
    (hA : EstimatorAsymptotics t γ est)
    (h : Tendsto (fun n => γ n / t n) atTop atTop) :
    Tendsto est atTop (𝓝 0) :=
  hA.overlocalized_regime id strictMono_id h

/-! ### 4. Subsequence Helpers & Sharp Window Equivalence (`↔`) -/

/-- Helper: if `a : ℕ → ℝ` is unbounded above, there is a strictly increasing subsequence
    tending to `+∞`. -/
lemma exists_subseq_atTop_of_not_bddAbove {a : ℕ → ℝ} (h : ¬ ∃ M : ℝ, ∀ n, a n ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop atTop := by
  have hunb : ∀ (N : ℕ) (M : ℝ), ∃ n ≥ N, M < a n := by
    intro N M
    set B : ℝ := max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ a)
    have hnot : ¬ ∀ n, a n ≤ B := fun hB => h ⟨B, hB⟩
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
    by_contra hlt
    push Not at hlt
    have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)
    have hle : a n ≤ B := le_trans (Finset.le_sup' a hmem) (le_max_right _ _)
    linarith
  choose next hnext_ge hnext_gt using hunb
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev => next (prev + 1) (k + 1 : ℝ))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext_ge (φ k + 1) (k + 1 : ℝ))
  have htend : Tendsto (a ∘ φ) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.ceil (max M 0) + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ m =>
      have hm : M ≤ (m + 1 : ℝ) := by
        have h1 : (Nat.ceil (max M 0) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show Nat.ceil (max M 0) ≤ m + 1 by omega)
        linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
      exact le_of_lt (lt_of_le_of_lt hm (hnext_gt (φ m + 1) (m + 1 : ℝ)))
  exact ⟨φ, hmono, htend⟩

/-- Every sequence of reals has a strictly increasing subsequence that is either bounded above
    or tends to `+∞`. -/
lemma exists_subseq_bddAbove_or_atTop (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ M : ℝ, ∀ k, a (φ k) ≤ M) ∨ Tendsto (a ∘ φ) atTop atTop) := by
  by_cases h : ∃ M : ℝ, ∀ n, a n ≤ M
  · exact ⟨id, strictMono_id, Or.inl h⟩
  · obtain ⟨φ, hmono, htend⟩ := exists_subseq_atTop_of_not_bddAbove h
    exact ⟨φ, hmono, Or.inr htend⟩

/-- Subsequence principle in `ℝ`: if every strictly increasing subsequence of `x` has a further
    strictly increasing subsequence converging to `L`, then `x → L`. -/
lemma tendsto_of_subseq_tendsto {x : ℕ → ℝ} {L : ℝ}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Tendsto (x ∘ ψ ∘ ρ) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose next hnext_ge hnext_dist using hfreq
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hmono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
  have hdist : ∀ k, ε ≤ dist (x (ψ k)) L := by
    intro k
    cases k with
    | zero => exact hnext_dist 0
    | succ m => exact hnext_dist (ψ m + 1)
  obtain ⟨ρ, _, hρ⟩ := h ψ hmono
  rw [Metric.tendsto_atTop] at hρ
  obtain ⟨K, hK⟩ := hρ ε hε
  have h1 := hK K le_rfl
  have h2 := hdist (ρ K)
  dsimp [Function.comp] at h1
  linarith

/-- **Theorem 1 (Sharp Localization Window `↔`)**:
    Assuming `t_n → +∞`, `γ_n → +∞`, and `EstimatorAsymptotics t γ est`,
    `est_n → 1/2` if and only if `γ_n / t_n → 0` and `D_n → +∞`. -/
theorem theorem_1_sharp_window_iff {t γ est : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hA : EstimatorAsymptotics t γ est) :
    Tendsto est atTop (𝓝 (1 / 2)) ↔
      Tendsto (fun n => γ n / t n) atTop (𝓝 0) ∧ Tendsto (D_seq t γ) atTop atTop := by
  constructor
  · -- Necessity (`→`)
    intro hest
    have hγt : Tendsto (fun n => γ n / t n) atTop (𝓝 0) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      -- Extract strictly increasing subsequence ψ with `ε ≤ |γ (ψ k) / t (ψ k)|`
      choose next hnext_ge hnext_dist using hfreq
      let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
        Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
      have hψ_ge : ∀ k, ε ≤ |γ (ψ k) / t (ψ k)| := by
        intro k
        have hd : ε ≤ dist (γ (ψ k) / t (ψ k)) 0 := by
          cases k with
          | zero => exact hnext_dist 0
          | succ m => exact hnext_dist (ψ m + 1)
        rwa [Real.dist_eq, sub_zero] at hd
      obtain ⟨ρ, hρ_mono, hcase⟩ := exists_subseq_bddAbove_or_atTop (fun k => γ (ψ k) / t (ψ k))
      have hcomp_mono : StrictMono (ψ ∘ ρ) := hψ_mono.comp hρ_mono
      have hest_sub : Tendsto (fun k => est (ψ (ρ k))) atTop (𝓝 (1 / 2)) :=
        hest.comp hcomp_mono.tendsto_atTop
      rcases hcase with ⟨M, hM⟩ | hatTop
      · -- Bounded above: extract convergent subsequence in `[ε, max M ε]`
        have ht_sub : Tendsto (fun k => t (ψ (ρ k))) atTop atTop :=
          ht.comp hcomp_mono.tendsto_atTop
        have hγ_sub : Tendsto (fun k => γ (ψ (ρ k))) atTop atTop :=
          hγ.comp hcomp_mono.tendsto_atTop
        have hpos_ev : ∀ᶠ k in atTop, ε ≤ γ (ψ (ρ k)) / t (ψ (ρ k)) := by
          filter_upwards [ht_sub.eventually_gt_atTop 0, hγ_sub.eventually_gt_atTop 0] with k htk hγk
          have hnn : 0 ≤ γ (ψ (ρ k)) / t (ψ (ρ k)) := div_nonneg hγk.le htk.le
          have := hψ_ge (ρ k)
          rwa [abs_of_nonneg hnn] at this
        obtain ⟨K0, hK0⟩ := eventually_atTop.mp hpos_ev
        let shift : ℕ → ℕ := fun k => k + K0
        have hshift_mono : StrictMono shift := fun a b hab => Nat.add_lt_add_right hab K0
        have hmem : ∀ k, γ (ψ (ρ (shift k))) / t (ψ (ρ (shift k))) ∈ Set.Icc ε M := by
          intro k
          exact ⟨hK0 (shift k) (Nat.le_add_left K0 k), hM (shift k)⟩
        obtain ⟨c, hc_mem, σ, hσ_mono, hσ_tend⟩ :=
          isCompact_Icc.tendsto_subseq hmem
        have hc_pos : 0 < c := lt_of_lt_of_le hε hc_mem.1
        have hfull_mono : StrictMono (ψ ∘ ρ ∘ shift ∘ σ) :=
          hcomp_mono.comp (hshift_mono.comp hσ_mono)
        have hlim1 : Tendsto (fun k => est (ψ (ρ (shift (σ k))))) atTop (𝓝 (1 / 2)) :=
          hest.comp hfull_mono.tendsto_atTop
        have hlim2 : Tendsto (fun k => est (ψ (ρ (shift (σ k))))) atTop (𝓝 (1 / (2 * (1 + c)))) :=
          hA.comparable_regime (ψ ∘ ρ ∘ shift ∘ σ) hfull_mono hc_pos hσ_tend
        have heq := tendsto_nhds_unique hlim1 hlim2
        have hlt : 1 / (2 * (1 + c)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      · -- Unbounded above: over-localized regime gives limit `0 ≠ 1/2`
        have hlim2 := hA.overlocalized_regime (ψ ∘ ρ) hcomp_mono hatTop
        have heq := tendsto_nhds_unique hest_sub hlim2
        norm_num at heq
    refine ⟨hγt, ?_⟩
    -- Now prove `D_n → +∞`
    by_contra hnotD
    rw [tendsto_atTop_atTop] at hnotD
    push Not at hnotD
    obtain ⟨M, hfreq⟩ := hnotD
    choose next hnext_ge hnext_lt using hfreq
    let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
    have hD_le : ∀ k, D_seq t γ (ψ k) ≤ M := by
      intro k
      cases k with
      | zero => exact le_of_lt (hnext_lt 0)
      | succ m => exact le_of_lt (hnext_lt (ψ m + 1))
    have ht_sub : Tendsto (fun k => t (ψ k)) atTop atTop := ht.comp hψ_mono.tendsto_atTop
    have hγ_sub : Tendsto (fun k => γ (ψ k)) atTop atTop := hγ.comp hψ_mono.tendsto_atTop
    have hlog_sub : Tendsto (fun k => log (t (ψ k))) atTop atTop := Real.tendsto_log_atTop.comp ht_sub
    have hloglog_div : Tendsto (fun k => log (log (t (ψ k))) / log (t (ψ k))) atTop (𝓝 0) :=
      tendsto_log_log_div_log.comp ht_sub
    have hO : ∃ C > 0, ∀ᶠ k in atTop, γ (ψ k) ≤ C * log (t (ψ k)) := by
      refine ⟨1, by norm_num, ?_⟩
      filter_upwards [hlog_sub.eventually_gt_atTop (4 * max M 1),
        hloglog_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hln hdiv
      have hln_pos : 0 < log (t (ψ k)) := by linarith [le_max_right M 1]
      have hll : log (log (t (ψ k))) < (1 / 4) * log (t (ψ k)) := by
        have := (div_lt_iff₀ hln_pos).mp hdiv
        linarith
      have hMle : M ≤ (1 / 4) * log (t (ψ k)) := by linarith [le_max_left M 1]
      have hDk := hD_le k
      unfold D_seq at hDk
      linarith
    obtain ⟨r, hr_pos, hrr, hest_diff⟩ := hA.log_regime ψ hψ_mono hO
    -- Show `B_seq t γ (ψ k) ≤ max M 0 + log 4` eventually
    set Bmax : ℝ := max M 0 + log 4
    have hB_le : ∀ᶠ k in atTop, B_seq t γ (ψ k) ≤ Bmax := by
      filter_upwards [hlog_sub.eventually_gt_atTop 4, hγ_sub.eventually_gt_atTop 1] with k hln hγn
      by_cases hbig : (1 / 4 : ℝ) * log (t (ψ k)) ≤ γ (ψ k)
      · have hlog_le : log (log (t (ψ k))) - log (γ (ψ k)) ≤ log 4 := by
          have h1 : log ((1 / 4 : ℝ) * log (t (ψ k))) ≤ log (γ (ψ k)) :=
            log_le_log (by linarith) hbig
          rw [log_mul (by norm_num) (by linarith)] at h1
          have h14 : log (1 / 4 : ℝ) = -log 4 := by rw [one_div, log_inv]
          linarith
        rw [B_eq_D_add]
        linarith [hD_le k, le_max_left M 0]
      · push Not at hbig
        have hlogγ_pos : 0 < log (γ (ψ k)) := log_pos hγn
        have hlog4_pos : 0 ≤ log 4 := log_nonneg (by norm_num)
        unfold B_seq
        linarith [le_max_right M 0]
    -- Therefore `r k ≥ δ > 0` eventually, forcing `(1/2 + r/4)/(1 + r) ≤ 1/2 - gap`
    set δ : ℝ := (1 / 2) * (ratioCoeff * exp (-Bmax / 2))
    have hδ_pos : 0 < δ := by
      have := ratioCoeff_pos
      positivity
    have hr_ge : ∀ᶠ k in atTop, δ ≤ r k := by
      filter_upwards [hB_le, hrr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hBk h1
      have hbase_pos : 0 < ratioCoeff * exp (-B_seq t γ (ψ k) / 2) :=
        mul_pos ratioCoeff_pos (exp_pos _)
      have hexp_ge : exp (-Bmax / 2) ≤ exp (-B_seq t γ (ψ k) / 2) :=
        exp_le_exp.mpr (by linarith)
      have hge1 : (1 / 2) * (ratioCoeff * exp (-B_seq t γ (ψ k) / 2)) < r k := by
        have := (lt_div_iff₀ hbase_pos).mp h1
        linarith
      have hge2 : δ ≤ (1 / 2) * (ratioCoeff * exp (-B_seq t γ (ψ k) / 2)) := by
        have := mul_le_mul_of_nonneg_left hexp_ge ratioCoeff_pos.le
        dsimp only [δ]
        linarith
      linarith
    set gap : ℝ := δ / (4 * (1 + δ))
    have hgap_pos : 0 < gap := by positivity
    have hmix_le : ∀ᶠ k in atTop, (1 / 2 + r k * (1 / 4)) / (1 + r k) ≤ 1 / 2 - gap := by
      filter_upwards [hr_ge] with k hrk
      have h1r : 0 < 1 + r k := by linarith
      have h1d : 0 < 1 + δ := by linarith
      have hdiff : (1 / 2 : ℝ) - (1 / 2 + r k * (1 / 4)) / (1 + r k) = r k / (4 * (1 + r k)) := by
        field_simp [h1r.ne']
        ring
      have hmono : gap ≤ r k / (4 * (1 + r k)) := by
        unfold gap
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hest_sub : Tendsto (fun k => est (ψ k)) atTop (𝓝 (1 / 2)) :=
      hest.comp hψ_mono.tendsto_atTop
    have hcontra : ∀ᶠ (k : ℕ) in atTop, False := by
      filter_upwards [hmix_le,
        hest_diff.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < gap / 3)),
        hest_sub.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) - gap / 3 < 1 / 2))] with k hmk hdk hek
      linarith
    obtain ⟨k, hk⟩ := hcontra.exists
    exact hk
  · -- Sufficiency (`←`)
    rintro ⟨hγt, hD⟩
    refine tendsto_of_subseq_tendsto fun ψ hψ_mono => ?_
    obtain ⟨ρ, hρ_mono, hcase⟩ := exists_subseq_bddAbove_or_atTop (fun k => γ (ψ k) / log (t (ψ k)))
    have hcomp_mono : StrictMono (ψ ∘ ρ) := hψ_mono.comp hρ_mono
    refine ⟨ρ, hρ_mono, ?_⟩
    rcases hcase with ⟨M, hM⟩ | hatTop
    · -- Case 1: `γ / log t` bounded above along `ψ ∘ ρ`
      have ht_sub : Tendsto (fun k => t (ψ (ρ k))) atTop atTop :=
        ht.comp hcomp_mono.tendsto_atTop
      have hD_sub : Tendsto (fun k => D_seq t γ (ψ (ρ k))) atTop atTop :=
        hD.comp hcomp_mono.tendsto_atTop
      have hlog_sub : Tendsto (fun k => log (t (ψ (ρ k)))) atTop atTop :=
        Real.tendsto_log_atTop.comp ht_sub
      set C : ℝ := max M 1
      have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hO : ∀ᶠ k in atTop, γ (ψ (ρ k)) ≤ C * log (t (ψ (ρ k))) := by
        filter_upwards [hlog_sub.eventually_gt_atTop 0] with k hln
        have h1 : γ (ψ (ρ k)) / log (t (ψ (ρ k))) ≤ C := le_trans (hM k) (le_max_left M 1)
        exact (div_le_iff₀ hln).mp h1
      have hB : Tendsto (fun k => B_seq t γ (ψ (ρ k))) atTop atTop := by
        have hB' := B_tendsto_atTop_of_D_and_O_log (t := t ∘ ψ ∘ ρ) (γ := γ ∘ ψ ∘ ρ)
          ht_sub hD_sub hC hO
        exact hB'
      obtain ⟨r, _, hrr, hest_diff⟩ := hA.log_regime (ψ ∘ ρ) hcomp_mono ⟨C, hC, hO⟩
      have hbase0 : Tendsto (fun k => ratioCoeff * exp (-B_seq t γ (ψ (ρ k)) / 2)) atTop (𝓝 0) := by
        have hnegB : Tendsto (fun k => -B_seq t γ (ψ (ρ k)) / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp hB).atBot_div_const (by norm_num)
        simpa using (tendsto_const_nhds (x := ratioCoeff)).mul (Real.tendsto_exp_atBot.comp hnegB)
      have hr0 : Tendsto r atTop (𝓝 0) := by
        have heq : r =ᶠ[atTop]
            (fun k => (r k / (ratioCoeff * exp (-B_seq t γ (ψ (ρ k)) / 2))) *
              (ratioCoeff * exp (-B_seq t γ (ψ (ρ k)) / 2))) := by
          filter_upwards with k
          have hpos : ratioCoeff * exp (-B_seq t γ (ψ (ρ k)) / 2) ≠ 0 :=
            (mul_pos ratioCoeff_pos (exp_pos _)).ne'
          exact (div_mul_cancel₀ (r k) hpos).symm
        refine Tendsto.congr' heq.symm ?_
        simpa using hrr.mul hbase0
      have hmix := mixture_tendsto_of_ratio (R := 0) le_rfl hr0
      have hsum := hest_diff.add hmix
      simpa [Function.comp_def] using hsum
    · -- Case 2: `γ / log t → +∞` along `ψ ∘ ρ`
      have hγt_sub : Tendsto (fun k => γ (ψ (ρ k)) / t (ψ (ρ k))) atTop (𝓝 0) :=
        hγt.comp hcomp_mono.tendsto_atTop
      exact hA.uniform_suppression_regime (ψ ∘ ρ) hcomp_mono hatTop hγt_sub

end

end MAIS.O69
