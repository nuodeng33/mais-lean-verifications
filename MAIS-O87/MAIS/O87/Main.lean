import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MAIS.O87.Flow
import MAIS.O83.InitLaw

/-!
# MAIS-O87: Negative Solution to MAIS-O87 (Sections 5.2, 6, and 7)

This module completes the end-to-end formalization of Robert Sneiderman's paper
*"A negative solution to MAIS-O87"* (September 2026; GitHub Issue
`Math-for-AI-Safety/MAIS#35`):
- **Lemma 2 (`not_all_adj_tendsto_atTop`)**: For `L ≥ 4` and `ε ∈ (0, 1]`, no gradient-flow
  trajectory has all adjacent logits `ℓ_c = z_{c-1, c}` (`1 ≤ c ≤ L`) and `q_c = z_{c+1, c}`
  (`1 ≤ c < L`) tending to `+∞`.
- **Section 6 (`adj_ge_of_probe_nonneg`)**: With `k = ⌈L/2⌉` and `P = a + k b`, whenever
  `P(w(t)) ≥ 0` and `A(w(t)) > 0` (`t ≥ 0`), every adjacent logit is bounded below by an
  explicit affine function of `A(w(t))` tending to `+∞`.
- **Theorem 1 (`o87_eventual_neg_probe`, `o87_prob_tendsto_zero_any_law`,
  `o87_prob_tendsto_zero`, `o87_no_uniform_lower_bound`)**:
  1. For every `L ≥ 4`, `ε ∈ (0, 1]`, and every finite initialization `w₀ ∈ ℝ³`, the test-state
     logit satisfies `a(t) + ⌈L/2⌉ b(t) < 0` for all sufficiently large `t`.
  2. For any probability law `μ` on `ℝ³` (and in particular `N(0, σ² I₃)` via
     `MAIS.O83.initMeasureU1 σ`), `q^{RL}_ε(t; σ, L) → 0` as `t → +∞`.
  3. Consequently, no uniform positive lower bound `(ε̄, δ)` exists for MAIS-O87.
-/

namespace MAIS.O87

open scoped BigOperators
open Filter Topology Set MeasureTheory

noncomputable section

/-! ### Helper lemmas for Section 5.2 (Lemma 2) -/

/-- No late crossing from `b < 0` to `b ≥ 0`: if `f` is differentiable, `f(t₀) < 0`,
and `f'(t) < 0` whenever `t ≥ t₀` and `f(t) ≥ 0`, then `f(t) < 0` for all `t ≥ t₀`. -/
lemma no_crossing_to_nonneg {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hneg0 : f t₀ < 0)
    (hflow : ∀ t ≥ t₀, 0 ≤ f t → f' t < 0) :
    ∀ t ≥ t₀, f t < 0 := by
  intro t₁ ht₁
  by_contra hge
  push Not at hge
  let S : Set ℝ := {t ∈ Icc t₀ t₁ | 0 ≤ f t}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_refl t₁⟩, hge⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_ge : t₀ ≤ tstar := htstar_mem.1.1
  have htstar_gt : t₀ < tstar := by
    rcases eq_or_lt_of_le htstar_ge with heq | hlt
    · exfalso; rw [← heq] at htstar_mem; linarith [htstar_mem.2]
    · exact hlt
  have hf_star : f tstar = 0 := by
    have hge0 : 0 ≤ f tstar := htstar_mem.2
    have hle0 : f tstar ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hev : ∀ᶠ t in 𝓝 tstar, 0 < f t :=
        hf_cont.continuousAt.eventually (Ioi_mem_nhds hpos)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let t' : ℝ := max t₀ (tstar - δ / 2)
      have ht'_lt : t' < tstar := max_lt htstar_gt (by linarith)
      have ht'_dist : dist t' tstar < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : tstar - δ / 2 ≤ t' := le_max_right _ _
        linarith
      have ht'_mem : t' ∈ S :=
        ⟨⟨le_max_left _ _, le_trans (le_of_lt ht'_lt) htstar_mem.1.2⟩, le_of_lt (hball ht'_dist)⟩
      have hle_inf : tstar ≤ t' := csInf_le hS_bdd ht'_mem
      linarith
    exact le_antisymm hle0 hge0
  have hderiv_neg : f' tstar < 0 := hflow tstar htstar_ge (by linarith)
  -- Since `f'(t*) < 0`, for `t < t*` sufficiently close to `t*`, `(f t - f t*) / (t - t*) < 0`,
  -- so `f t > f t* = 0`, contradicting `t* = sInf S`.
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hderiv tstar)).eventually (Iio_mem_nhds hderiv_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ, hball⟩ := hslope
  let t' : ℝ := max t₀ (tstar - δ / 2)
  have ht'_lt : t' < tstar := max_lt htstar_gt (by linarith)
  have ht'_ne : t' ≠ tstar := ne_of_lt ht'_lt
  have ht'_dist : dist t' tstar < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : tstar - δ / 2 ≤ t' := le_max_right _ _
    linarith
  have hneg_slope : slope f tstar t' < 0 := hball ht'_dist ht'_ne
  rw [slope_def_field, hf_star, sub_zero, div_neg_iff] at hneg_slope
  have ht'_pos : 0 < f t' := by
    rcases hneg_slope with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have ht'_mem : t' ∈ S :=
    ⟨⟨le_max_left _ _, le_trans (le_of_lt ht'_lt) htstar_mem.1.2⟩, le_of_lt ht'_pos⟩
  have hle_inf : tstar ≤ t' := csInf_le hS_bdd ht'_mem
  linarith

/-- Equation (14): When `L ≥ 4`, `A(w) > 0`, `h = z_{0,1} ≥ 0`, and `b ≥ 0`,
`b' ≤ C * exp (-n(h + d)) - μ₁ * K * exp (-(h + 2b))`. -/
lemma gradJ_b_le_of_b_nonneg {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : W) (hA : 0 < coordA w) (hh : 0 ≤ logit w 0 1) (hb : 0 ≤ w 1) :
    gradJ L ε w 1 ≤
      Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) -
      coinWeight L ε 1 * Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) := by
  have hL1 : 1 ≤ L := by omega
  have hd_pos : 0 < w 2 := by unfold coordA at hA; linarith
  -- Bound positive part `∑ c ∈ Icc 1 L, μ_c * (P_c)_1 ≤ C * exp (-n (h + d))`
  have hP_bound : ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c 1 ≤
      Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) := by
    calc
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c 1
        ≤ ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
            (Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
          have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (coinWeight_pos hL1 hε0 hε1))
          by_cases hceq1 : c = 1
          · subst hceq1
            rw [P1_b_eq_zero]
            exact mul_nonneg (le_of_lt (Cconst_pos hL1)) (le_of_lt (Real.exp_pos _))
          · have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
            have hc2 : 2 ≤ c := by omega
            refine Pc_le_exp hL1 w hcL (by linarith) (fun p _ => ?_) 1
            have hident : logit w p c = logit w 0 1 + (p : ℝ) * w 1 + ((c : ℝ) - 1) * w 2 := by
              unfold logit; ring
            rw [hident]
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            have hc1' : (1 : ℝ) ≤ (c : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
              linarith
            nlinarith
      _ = (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c) *
            (Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2))) := by
          rw [← Finset.sum_mul]
      _ = Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) := by
          rw [sum_coinWeight hL1 ε, one_mul]
  -- Bound negative part `∑ c ∈ Icc 1 L, μ_c * (N_c)_1 ≥ μ₁ * K * exp (-(h + 2b))`
  have hN_bound : coinWeight L ε 1 * Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) ≤
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Nc L w c 1 := by
    have h1mem : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_refl 1, hL1⟩
    have hsingle := Finset.single_le_sum (f := fun c => coinWeight L ε c * Nc L w c 1)
      (fun c hc => mul_nonneg (le_of_lt (coinWeight_pos hL1 hε0 hε1))
        (Nc_nonneg w (Finset.mem_Icc.mp hc).2 1)) h1mem
    have hq1 : logit w 2 1 = logit w 0 1 + 2 * w 1 := by unfold logit; norm_num; ring
    have hN1 : Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) ≤ Nc L w 1 1 := by
      rw [← hq1]
      exact Nc_ge_exp hL1 w (le_refl 1) (by omega) (by linarith) 1
    have hmul := mul_le_mul_of_nonneg_left hN1 (le_of_lt (coinWeight_pos (c := 1) hL1 hε0 hε1))
    linarith
  -- Combine `gradJ = ∑ μ_c (P_c - N_c)`
  have hsplit : gradJ L ε w 1 =
      (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c 1) -
      (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Nc L w c 1) := by
    unfold gradJ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [gradJc_eq_Pc_sub_Nc w (Finset.mem_Icc.mp hc).2 1, mul_sub]
  linarith

/-- Positive-coordinate bound for `j ∈ {0, 2}` when `b ≥ 0`, `h ≥ 0`, `A > 0`. -/
lemma gradJ_ad_le_of_b_nonneg {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : W) (hA : 0 < coordA w) (hh : 0 ≤ logit w 0 1) (hb : 0 ≤ w 1) (j : Fin 3) :
    gradJ L ε w j ≤
      Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) +
      Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) -
      coinWeight L ε 1 * Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) := by
  have hL1 : 1 ≤ L := by omega
  have hd_pos : 0 < w 2 := by unfold coordA at hA; linarith
  have hP_bound : ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c j ≤
      Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) +
      Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) := by
    calc
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c j
        ≤ ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
            (Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) +
             Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (coinWeight_pos hL1 hε0 hε1))
          by_cases hceq1 : c = 1
          · subst hceq1
            have h1 := P1_le_exp hL1 w hh j
            have h2 : 0 ≤ Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) :=
              mul_nonneg (le_of_lt (Cconst_pos hL1)) (le_of_lt (Real.exp_pos _))
            linarith
          · have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
            have hc2 : 2 ≤ c := by omega
            have h1 : Pc L w c j ≤ Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) := by
              refine Pc_le_exp hL1 w hcL (by linarith) (fun p _ => ?_) j
              have hident : logit w p c = logit w 0 1 + (p : ℝ) * w 1 + ((c : ℝ) - 1) * w 2 := by
                unfold logit; ring
              rw [hident]
              have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
              have hc1' : (1 : ℝ) ≤ (c : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
                linarith
              nlinarith
            have h2 : 0 ≤ Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) :=
              mul_nonneg (le_of_lt (Cconst_pos hL1)) (le_of_lt (Real.exp_pos _))
            linarith
      _ = (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c) *
            (Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) +
             Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2))) := by
          rw [← Finset.sum_mul]
      _ = Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) +
          Cconst L * Real.exp (- (nExp L : ℝ) * (logit w 0 1 + w 2)) := by
          rw [sum_coinWeight hL1 ε, one_mul]
  have hN_bound : coinWeight L ε 1 * Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) ≤
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Nc L w c j := by
    have h1mem : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_refl 1, hL1⟩
    have hsingle := Finset.single_le_sum (f := fun c => coinWeight L ε c * Nc L w c j)
      (fun c hc => mul_nonneg (le_of_lt (coinWeight_pos hL1 hε0 hε1))
        (Nc_nonneg w (Finset.mem_Icc.mp hc).2 j)) h1mem
    have hq1 : logit w 2 1 = logit w 0 1 + 2 * w 1 := by unfold logit; norm_num; ring
    have hN1 : Kconst L * Real.exp (- (logit w 0 1 + 2 * w 1)) ≤ Nc L w 1 j := by
      rw [← hq1]
      exact Nc_ge_exp hL1 w (le_refl 1) (by omega) (by linarith) j
    have hmul := mul_le_mul_of_nonneg_left hN1 (le_of_lt (coinWeight_pos (c := 1) hL1 hε0 hε1))
    linarith
  have hsplit : gradJ L ε w j =
      (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Pc L w c j) -
      (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Nc L w c j) := by
    unfold gradJ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [gradJc_eq_Pc_sub_Nc w (Finset.mem_Icc.mp hc).2 j, mul_sub]
  linarith

/-! ### Section 5.2 (Lemma 2): The adjacent logits cannot all tend to `+∞` -/

/-- **Lemma 2 (Section 5.2)**: For `L ≥ 4` and `ε ∈ (0, 1]`, no gradient-flow trajectory
has all left-adjacent logits `ℓ_c` (`1 ≤ c ≤ L`) and right-adjacent logits `q_c` (`1 ≤ c < L`)
tending to `+∞`. -/
theorem not_all_adj_tendsto_atTop {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w)
    (hL_adj : ∀ c, 1 ≤ c → c ≤ L → Tendsto (fun t => logit (w t) (c - 1) c) atTop atTop)
    (hR_adj : ∀ c, 1 ≤ c → c < L → Tendsto (fun t => logit (w t) (c + 1) c) atTop atTop) :
    False := by
  have hL1 : 1 ≤ L := by omega
  have hn3 : 3 ≤ nExp L := nExp_ge_three hL
  have hn3R : (3 : ℝ) ≤ (nExp L : ℝ) := by exact_mod_cast hn3
  have hCpos : 0 < Cconst L := Cconst_pos hL1
  have hKpos : 0 < Kconst L := Kconst_pos L
  have hμ1pos : 0 < coinWeight L ε 1 := coinWeight_pos hL1 hε0 hε1
  have hA_top := A_tendsto_atTop hL1 hε0 hε1 hw
  have hh_top := hL_adj 1 (le_refl 1) hL1
  -- Threshold `A₀` so that `C * exp (-n * A₀) < μ₁ * K`
  let A₀ : ℝ := max 1 ((Real.log (Cconst L / (coinWeight L ε 1 * Kconst L)) + 1) / (nExp L : ℝ))
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [tendsto_atTop_atTop] at hA_top hh_top
  obtain ⟨TA, hTA⟩ := hA_top A₀
  obtain ⟨Th, hTh⟩ := hh_top 0
  let T₁ : ℝ := max TA Th
  -- For all `t ≥ T₁`, whenever `b(t) ≥ 0`, we have `b'(t) < 0`
  have hb_neg_deriv : ∀ t ≥ T₁, 0 ≤ w t 1 → gradJ L ε (w t) 1 < 0 := by
    intro t ht hb
    have hAt : A₀ ≤ coordA (w t) := hTA t (le_trans (le_max_left TA Th) ht)
    have hht : 0 ≤ logit (w t) 0 1 := hTh t (le_trans (le_max_right TA Th) ht)
    have h14 := gradJ_b_le_of_b_nonneg hL hε0 hε1 (w t) (lt_of_lt_of_le hA₀_pos hAt) hht hb
    -- Show `C * exp (-n(h + d)) < μ₁ * K * exp (-(h + 2b))`
    have hexp_gap : (nExp L : ℝ) * A₀ ≤
        (nExp L : ℝ) * (logit (w t) 0 1 + w t 2) - (logit (w t) 0 1 + 2 * w t 1) := by
      have hd : w t 2 = coordA (w t) + w t 1 := by unfold coordA; ring
      rw [hd]
      nlinarith
    have hlog_lt : Real.log (Cconst L / (coinWeight L ε 1 * Kconst L)) <
        (nExp L : ℝ) * A₀ := by
      have h1 : (Real.log (Cconst L / (coinWeight L ε 1 * Kconst L)) + 1) / (nExp L : ℝ) ≤ A₀ :=
        le_max_right _ _
      have hn_pos : (0 : ℝ) < (nExp L : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      field_simp at h2 ⊢
      linarith
    have hratio : Cconst L / (coinWeight L ε 1 * Kconst L) <
        Real.exp ((nExp L : ℝ) * (logit (w t) 0 1 + w t 2) - (logit (w t) 0 1 + 2 * w t 1)) := by
      rw [← Real.exp_log (by positivity : 0 < Cconst L / (coinWeight L ε 1 * Kconst L))]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hlog_lt hexp_gap)
    have hstrict : Cconst L * Real.exp (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)) <
        coinWeight L ε 1 * Kconst L * Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
      have hpos1 : 0 < coinWeight L ε 1 * Kconst L := by positivity
      rw [div_lt_iff₀ hpos1] at hratio
      have hmul := mul_lt_mul_of_pos_right hratio (Real.exp_pos (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)))
      have heq1 : Real.exp ((nExp L : ℝ) * (logit (w t) 0 1 + w t 2) - (logit (w t) 0 1 + 2 * w t 1)) *
          Real.exp (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)) =
          Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_right_comm, heq1] at hmul
      linarith
    linarith
  -- Split into Case 1 (`∀ t ≥ T₁, 0 ≤ b(t)`) vs Case 2 (`∃ t₀ ≥ T₁, b(t₀) < 0`)
  by_cases hcase : ∀ t ≥ T₁, 0 ≤ w t 1
  · -- Case 1: `b(t) ≥ 0` for all `t ≥ T₁`. Then `b'(t) < 0`, so `0 ≤ b(t) ≤ b(T₁)` for all `t ≥ T₁`.
    have hb_anti : AntitoneOn (fun t => w t 1) (Ici T₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T₁)
        (hw.continuous_coord 1).continuousOn
        (fun t _ => (hw t 1).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hw t 1).deriv]
      have ht_ge : T₁ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact le_of_lt (hb_neg_deriv t ht_ge (hcase t ht_ge))
    let B₀ : ℝ := w T₁ 1
    have hB₀_nonneg : 0 ≤ B₀ := hcase T₁ (le_refl T₁)
    have hb_le_B₀ : ∀ t ≥ T₁, w t 1 ≤ B₀ := fun t ht =>
      hb_anti (mem_Ici.mpr (le_refl T₁)) (mem_Ici.mpr ht) ht
    -- Choose `T₂ ≥ T₁` so large that both positive ratios are `< 1/2`
    let Mh : ℝ := max 1 ((Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) + 2 * B₀ + 1) /
      ((horizon L : ℝ) - 1))
    let MA : ℝ := max 1 ((Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) + 2 * B₀ + 1) /
      (nExp L : ℝ))
    obtain ⟨Th2, hTh2⟩ := hh_top Mh
    obtain ⟨TA2, hTA2⟩ := hA_top MA
    let T₂ : ℝ := max T₁ (max Th2 TA2)
    have hderiv_ad_neg : ∀ t ≥ T₂, ∀ j : Fin 3, gradJ L ε (w t) j < 0 := by
      intro t ht j
      have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
      have hth2 : Th2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have htA2 : TA2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have hAt_pos : 0 < coordA (w t) := lt_of_lt_of_le hA₀_pos (hTA t (le_trans (le_max_left _ _) ht1))
      have hht : Mh ≤ logit (w t) 0 1 := hTh2 t hth2
      have hht0 : 0 ≤ logit (w t) 0 1 := le_trans (by positivity : (0 : ℝ) ≤ 1) (le_trans (le_max_left _ _) hht)
      have hbt0 : 0 ≤ w t 1 := hcase t ht1
      have hbtB : w t 1 ≤ B₀ := hb_le_B₀ t ht1
      have hAtMA : MA ≤ coordA (w t) := hTA2 t htA2
      have hbound := gradJ_ad_le_of_b_nonneg hL hε0 hε1 (w t) hAt_pos hht0 hbt0 j
      -- Term 1: `C * exp (-H * h) < (μ₁ * K / 2) * exp (-(h + 2b))`
      have hH_ge : (7 : ℝ) ≤ (horizon L : ℝ) - 1 := by
        unfold horizon; have : (8 : ℝ) ≤ (2 * L : ℕ) := by exact_mod_cast (by omega : 8 ≤ 2 * L)
        linarith
      have hlog_val_pos : 0 < 2 * Cconst L / (coinWeight L ε 1 * Kconst L) := by positivity
      have ht1_strict : Cconst L * Real.exp (- (horizon L : ℝ) * logit (w t) 0 1) <
          (coinWeight L ε 1 * Kconst L / 2) * Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
        have hgap : Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) <
            ((horizon L : ℝ) - 1) * logit (w t) 0 1 - 2 * w t 1 := by
          have h1 : (Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) + 2 * B₀ + 1) /
              ((horizon L : ℝ) - 1) ≤ logit (w t) 0 1 := le_trans (le_max_right _ _) hht
          have hpos : 0 < (horizon L : ℝ) - 1 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
          field_simp at h2 ⊢
          linarith
        have hr := Real.exp_lt_exp.mpr hgap
        rw [Real.exp_log hlog_val_pos, div_lt_iff₀ (by positivity : 0 < coinWeight L ε 1 * Kconst L)] at hr
        have hmul := mul_lt_mul_of_pos_right hr (Real.exp_pos (- (horizon L : ℝ) * logit (w t) 0 1))
        have heq : Real.exp (((horizon L : ℝ) - 1) * logit (w t) 0 1 - 2 * w t 1) *
            (coinWeight L ε 1 * Kconst L) *
            Real.exp (- (horizon L : ℝ) * logit (w t) 0 1) =
            (coinWeight L ε 1 * Kconst L) * Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
          rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
        rw [heq] at hmul
        linarith
      -- Term 2: `C * exp (-n(h + d)) < (μ₁ * K / 2) * exp (-(h + 2b))`
      have ht2_strict : Cconst L * Real.exp (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)) <
          (coinWeight L ε 1 * Kconst L / 2) * Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
        have hgap : Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) <
            (nExp L : ℝ) * (logit (w t) 0 1 + w t 2) - (logit (w t) 0 1 + 2 * w t 1) := by
          have h1 : (Real.log (2 * Cconst L / (coinWeight L ε 1 * Kconst L)) + 2 * B₀ + 1) /
              (nExp L : ℝ) ≤ coordA (w t) := le_trans (le_max_right _ _) hAtMA
          have hpos : (0 : ℝ) < (nExp L : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
          field_simp at h2 ⊢
          have hd : w t 2 = coordA (w t) + w t 1 := by unfold coordA; ring
          rw [hd]
          nlinarith
        have hr := Real.exp_lt_exp.mpr hgap
        rw [Real.exp_log hlog_val_pos, div_lt_iff₀ (by positivity : 0 < coinWeight L ε 1 * Kconst L)] at hr
        have hmul := mul_lt_mul_of_pos_right hr (Real.exp_pos (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)))
        have heq : Real.exp ((nExp L : ℝ) * (logit (w t) 0 1 + w t 2) - (logit (w t) 0 1 + 2 * w t 1)) *
            (coinWeight L ε 1 * Kconst L) *
            Real.exp (- (nExp L : ℝ) * (logit (w t) 0 1 + w t 2)) =
            (coinWeight L ε 1 * Kconst L) * Real.exp (- (logit (w t) 0 1 + 2 * w t 1)) := by
          rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
        rw [heq] at hmul
        linarith
      linarith
    -- Then `h(t) = a(t) + d(t)` has negative derivative on `[T₂, ∞)`, contradicting `h(t) → +∞`
    have hh_anti : AntitoneOn (fun t => logit (w t) 0 1) (Ici T₂) := by
      have hderiv_h : ∀ t, HasDerivAt (fun u => logit (w u) 0 1)
          (gradJ L ε (w t) 0 + gradJ L ε (w t) 2) t := fun t => by
        have h := (hw t 0).add (hw t 2)
        have hfun : (fun u => logit (w u) 0 1) = fun u => w u 0 + w u 2 := by
          ext u; unfold logit; simp
        rwa [hfun]
      refine antitoneOn_of_deriv_nonpos (convex_Ici T₂)
        (fun t _ => (hderiv_h t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv_h t).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hderiv_h t).deriv]
      have ht2 : T₂ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [hderiv_ad_neg t ht2 0, hderiv_ad_neg t ht2 2]
    obtain ⟨T3, hT3⟩ := hh_top (logit (w T₂) 0 1 + 1)
    let T4 : ℝ := max T₂ T3
    have hle := hh_anti (mem_Ici.mpr (le_refl T₂)) (mem_Ici.mpr (le_max_left T₂ T3)) (le_max_left T₂ T3)
    have hge := hT3 T4 (le_max_right T₂ T3)
    linarith
  · -- Case 2: `∃ t₀ ≥ T₁, b(t₀) < 0`. By `no_crossing_to_nonneg`, `b(t) < 0` for all `t ≥ t₀`.
    push Not at hcase
    obtain ⟨t₀, ht₀, hb₀⟩ := hcase
    have hb_neg : ∀ t ≥ t₀, w t 1 < 0 :=
      no_crossing_to_nonneg (fun t => hw t 1) hb₀ (fun t ht hb => hb_neg_deriv t (le_trans ht₀ ht) hb)
    -- Threshold `Q₀` so that `C * exp (-n * q) ≤ (K / 2) * exp (-q)` for all `q ≥ Q₀`
    let Q₀ : ℝ := max 1 ((Real.log (2 * Cconst L / Kconst L) + 1) / ((nExp L : ℝ) - 1))
    have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    -- Find a common time `T_Q` such that for all `1 ≤ c < L` and `t ≥ T_Q`, `q_c(t) ≥ Q₀`
    have hQ_all : ∃ T_Q : ℝ, ∀ t ≥ T_Q, ∀ c ∈ Finset.Icc 1 (L - 1), Q₀ ≤ logit (w t) (c + 1) c := by
      have hex : ∀ c ∈ Finset.Icc 1 (L - 1), ∃ Tc : ℝ, ∀ t ≥ Tc, Q₀ ≤ logit (w t) (c + 1) c := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hcL : c < L := by have := (Finset.mem_Icc.mp hc).2; omega
        exact (tendsto_atTop_atTop.mp (hR_adj c hc1 hcL)) Q₀
      choose Tc hTc using hex
      refine ⟨(Finset.Icc 1 (L - 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
        (fun c => if hc : c ∈ Finset.Icc 1 (L - 1) then Tc c hc else 0), fun t ht c hc => ?_⟩
      apply hTc c hc t
      have hle := Finset.le_sup' (f := fun c => if hc : c ∈ Finset.Icc 1 (L - 1) then Tc c hc else 0) hc
      rw [dite_eq_left hc] at hle
      exact le_trans hle ht
    obtain ⟨T_Q, hT_Q⟩ := hQ_all
    -- Threshold `A_1` so that `C * exp (-n * A_1) < μ_{L-1} * (K / 2)`
    have hμLm1_pos : 0 < coinWeight L ε (L - 1) := coinWeight_pos hL1 hε0 hε1
    let A₁ : ℝ := max 1 ((Real.log (2 * Cconst L / (coinWeight L ε (L - 1) * Kconst L)) + 1) / (nExp L : ℝ))
    obtain ⟨TA1, hTA1⟩ := hA_top A₁
    let T₃ : ℝ := max t₀ (max T_Q TA1)
    -- Show `gradJ L ε (w t) j < 0` for all `t ≥ T₃` and every `j : Fin 3`
    have hgrad_neg : ∀ t ≥ T₃, ∀ j : Fin 3, gradJ L ε (w t) j < 0 := by
      intro t ht j
      have ht_t0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
      have ht_Q : T_Q ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have ht_A : TA1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have hbt : w t 1 < 0 := hb_neg t ht_t0
      have hAt : A₁ ≤ coordA (w t) := hTA1 t ht_A
      -- Eq. (15): for every `1 ≤ c < L`, `gradJc L (w t) c j ≤ -(K / 2) * exp (-q_c)`
      have h15 : ∀ c ∈ Finset.Icc 1 (L - 1),
          gradJc L (w t) c j ≤ - (Kconst L / 2) * Real.exp (- logit (w t) (c + 1) c) := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hcL : c < L := by have := (Finset.mem_Icc.mp hc).2; omega
        have hqc : Q₀ ≤ logit (w t) (c + 1) c := hT_Q t ht_Q c hc
        have hqc0 : 0 ≤ logit (w t) (c + 1) c := le_trans (le_of_lt hQ₀_pos) hqc
        -- Since `b < 0`, for all `p < c`, `z_{p,c} ≥ z_{c-1,c} = q_c - 2b ≥ q_c`
        have hmin_c : ∀ p, p < c → logit (w t) (c + 1) c ≤ logit (w t) p c := by
          intro p hp
          have hdiff : logit (w t) p c - logit (w t) (c + 1) c =
              ((p : ℝ) - ((c : ℝ) + 1)) * w t 1 := by unfold logit; push_cast; ring
          have hneg : (p : ℝ) - ((c : ℝ) + 1) ≤ 0 := by
            have : (p : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_of_lt hp
            linarith
          nlinarith
        have hPc := Pc_le_exp hL1 (w t) (le_of_lt hcL) hqc0 hmin_c j
        have hNc := Nc_ge_exp hL1 (w t) hc1 hcL hqc0 j
        have hC_le : Cconst L * Real.exp (- (nExp L : ℝ) * logit (w t) (c + 1) c) ≤
            (Kconst L / 2) * Real.exp (- logit (w t) (c + 1) c) := by
          have h1 : (Real.log (2 * Cconst L / Kconst L) + 1) / ((nExp L : ℝ) - 1) ≤
              logit (w t) (c + 1) c := le_trans (le_max_right _ _) hqc
          have hpos : 0 < (nExp L : ℝ) - 1 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
          field_simp at h2 ⊢
          have hgap : Real.log (2 * Cconst L / Kconst L) ≤
              ((nExp L : ℝ) - 1) * logit (w t) (c + 1) c := by linarith
          have hr := Real.exp_le_exp.mpr hgap
          rw [Real.exp_log (by positivity : 0 < 2 * Cconst L / Kconst L), div_le_iff₀ hKpos] at hr
          have hmul := mul_le_mul_of_nonneg_right hr (le_of_lt (Real.exp_pos (- (nExp L : ℝ) * logit (w t) (c + 1) c)))
          have heq : Real.exp (((nExp L : ℝ) - 1) * logit (w t) (c + 1) c) * Kconst L *
              Real.exp (- (nExp L : ℝ) * logit (w t) (c + 1) c) =
              Kconst L * Real.exp (- logit (w t) (c + 1) c) := by
            rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
          rw [heq] at hmul
          ring_nf at hmul ⊢; linarith
        rw [gradJc_eq_Pc_sub_Nc (w t) (le_of_lt hcL) j]
        linarith
      -- Bound `c = L` using `ℓ_L = q_{L-1} + A`
      have hLm1_mem : L - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have hqLm1 : Q₀ ≤ logit (w t) L (L - 1) := by
        have h := hT_Q t ht_Q (L - 1) hLm1_mem
        have heq : L - 1 + 1 = L := by omega
        rwa [heq] at h
      have hqLm1_pos : 0 ≤ logit (w t) L (L - 1) := le_trans (le_of_lt hQ₀_pos) hqLm1
      have hAt_pos : 0 ≤ coordA (w t) := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_trans (le_max_left _ _) hAt)
      have hPL : Pc L (w t) L j ≤
          Cconst L * Real.exp (- (nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t))) := by
        refine Pc_le_exp hL1 (w t) (le_refl L) (by linarith) (fun p hp => ?_) j
        have hident : logit (w t) p L - (logit (w t) L (L - 1) + coordA (w t)) =
            ((p : ℝ) - ((L : ℝ) - 1)) * w t 1 := by
          unfold logit coordA
          have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
          rw [hcast]; ring
        have hle0 : (p : ℝ) - ((L : ℝ) - 1) ≤ 0 := by
          have : (p : ℝ) ≤ (L : ℝ) - 1 := by
            have : p ≤ L - 1 := by omega
            have h1 : (p : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub (by omega : 1 ≤ L)] at h1; simpa using h1
          linarith
        nlinarith
      have hPL_lt : coinWeight L ε L * gradJc L (w t) L j <
          coinWeight L ε (L - 1) * (Kconst L / 2) * Real.exp (- logit (w t) L (L - 1)) := by
        have hcwL_le : coinWeight L ε L ≤ 1 := by
          have hsum := sum_coinWeight hL1 ε
          have hmem : L ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hL1, le_refl L⟩
          have hle := Finset.single_le_sum (f := fun c => coinWeight L ε c)
            (fun c _ => le_of_lt (coinWeight_pos hL1 hε0 hε1)) hmem
          linarith
        rw [gradJc_eq_Pc_sub_Nc (w t) (le_refl L) j, Nc_top, sub_zero]
        have h1 : coinWeight L ε L * Pc L (w t) L j ≤ Pc L (w t) L j := by
          have hp0 := Pc_nonneg (w t) (le_refl L) j
          nlinarith
        have h2 : Cconst L * Real.exp (- (nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t))) <
            coinWeight L ε (L - 1) * (Kconst L / 2) * Real.exp (- logit (w t) L (L - 1)) := by
          have hA_in : (Real.log (2 * Cconst L / (coinWeight L ε (L - 1) * Kconst L)) + 1) /
              (nExp L : ℝ) ≤ coordA (w t) := le_trans (le_max_right _ _) hAt
          have hn_pos : (0 : ℝ) < (nExp L : ℝ) := by linarith
          have hmulA := mul_le_mul_of_nonneg_left hA_in (le_of_lt hn_pos)
          field_simp at hmulA ⊢
          have hgap : Real.log (2 * Cconst L / (coinWeight L ε (L - 1) * Kconst L)) <
              (nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t)) - logit (w t) L (L - 1) := by
            nlinarith
          have hr := Real.exp_lt_exp.mpr hgap
          rw [Real.exp_log (by positivity : 0 < 2 * Cconst L / (coinWeight L ε (L - 1) * Kconst L)),
            div_lt_iff₀ (by positivity : 0 < coinWeight L ε (L - 1) * Kconst L)] at hr
          have hmul := mul_lt_mul_of_pos_right hr
            (Real.exp_pos (- (nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t))))
          have heq : Real.exp ((nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t)) - logit (w t) L (L - 1)) *
              (coinWeight L ε (L - 1) * Kconst L) *
              Real.exp (- (nExp L : ℝ) * (logit (w t) L (L - 1) + coordA (w t))) =
              (coinWeight L ε (L - 1) * Kconst L) * Real.exp (- logit (w t) L (L - 1)) := by
            rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
          rw [heq] at hmul
          ring_nf at hmul ⊢; linarith
        linarith
      -- Split `gradJ` into `c ∈ Icc 1 (L - 1)` plus `c = L`
      have hsplit : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hLnot : L ∉ Finset.Icc 1 (L - 1) := by simp only [Finset.mem_Icc]; omega
      unfold gradJ
      rw [hsplit, Finset.sum_insert hLnot]
      -- Pull out `c = L - 1` from `Icc 1 (L - 1)`; all remaining terms in `Icc 1 (L - 1)` are `≤ 0`
      have hsum_le : ∑ c ∈ Finset.Icc 1 (L - 1), coinWeight L ε c * gradJc L (w t) c j ≤
          coinWeight L ε (L - 1) * gradJc L (w t) (L - 1) j := by
        have hsub : ∑ c ∈ (Finset.Icc 1 (L - 1)).erase (L - 1),
            coinWeight L ε c * gradJc L (w t) c j ≤ 0 := by
          refine Finset.sum_nonpos fun c hc => ?_
          have hc' := Finset.mem_of_mem_erase hc
          have hneg : gradJc L (w t) c j ≤ 0 := by
            have := h15 c hc'
            have hpos : 0 ≤ (Kconst L / 2) * Real.exp (- logit (w t) (c + 1) c) := by positivity
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (coinWeight_pos hL1 hε0 hε1)) hneg
        have hadd := Finset.add_sum_erase (Finset.Icc 1 (L - 1))
          (fun c => coinWeight L ε c * gradJc L (w t) c j) hLm1_mem
        linarith
      have hLm1_15 : gradJc L (w t) (L - 1) j ≤ - (Kconst L / 2) * Real.exp (- logit (w t) L (L - 1)) := by
        have h := h15 (L - 1) hLm1_mem
        have heq : L - 1 + 1 = L := by omega
        rwa [heq] at h
      have hLm1_mul : coinWeight L ε (L - 1) * gradJc L (w t) (L - 1) j ≤
          - (coinWeight L ε (L - 1) * (Kconst L / 2) * Real.exp (- logit (w t) L (L - 1))) := by
        have h := mul_le_mul_of_nonneg_left hLm1_15 (le_of_lt hμLm1_pos)
        linarith
      linarith
    -- Thus `q₁(t) = a(t) + 2 b(t) + d(t)` has negative derivative on `[T₃, ∞)`, contradicting `q₁ → +∞`
    have hq1_anti : AntitoneOn (fun t => logit (w t) 2 1) (Ici T₃) := by
      have hderiv_q1 : ∀ t, HasDerivAt (fun u => logit (w u) 2 1)
          (gradJ L ε (w t) 0 + 2 * gradJ L ε (w t) 1 + gradJ L ε (w t) 2) t := fun t => by
        have h := ((hw t 0).add ((hw t 1).const_mul 2)).add (hw t 2)
        have hfun : (fun u => logit (w u) 2 1) = fun u => w u 0 + 2 * w u 1 + w u 2 := by
          ext u; unfold logit; norm_num; ring
        rwa [hfun]
      refine antitoneOn_of_deriv_nonpos (convex_Ici T₃)
        (fun t _ => (hderiv_q1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv_q1 t).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hderiv_q1 t).deriv]
      have ht3 : T₃ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [hgrad_neg t ht3 0, hgrad_neg t ht3 1, hgrad_neg t ht3 2]
    have hq1_top := tendsto_atTop_atTop.mp (hR_adj 1 (le_refl 1) (by omega))
    obtain ⟨T4, hT4⟩ := hq1_top (logit (w T₃) 2 1 + 1)
    let T5 : ℝ := max T₃ T4
    have hle := hq1_anti (mem_Ici.mpr (le_refl T₃)) (mem_Ici.mpr (le_max_left T₃ T4)) (le_max_left T₃ T4)
    have hge := hT4 T5 (le_max_right T₃ T4)
    linarith

/-! ### Section 6: From the adjacent states to the test state `P = a + k b` -/

/-- Section 6 unified lower bound (Equations (16) and (17)):
For `L ≥ 4`, `k = ⌈L/2⌉`, and any state `w` with `A > 0`, `R ≥ R₀`, `S ≥ S₀`, and `P = a + k b ≥ 0`,
every adjacent logit (`ℓ_c` for `1 ≤ c ≤ L` and `q_c` for `1 ≤ c < L`) is at least
`min (A / k + ((k - 1) / k) * S₀) (A / 2 - L * |R₀|)`. -/
lemma adj_logits_ge_of_probe_nonneg {L : ℕ} (hL : 4 ≤ L) (w : W) {R₀ S₀ : ℝ}
    (hA : 0 < coordA w) (hR : R₀ ≤ coordR w) (hS : S₀ ≤ coordS w) (hP : 0 ≤ probeLogit L w) :
    let lb : ℝ := min (coordA w / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * S₀)
                      (coordA w / 2 - (L : ℝ) * |R₀|)
    (∀ c, 1 ≤ c → c ≤ L → lb ≤ logit w (c - 1) c) ∧
    (∀ c, 1 ≤ c → c < L → lb ≤ logit w (c + 1) c) := by
  intro lb
  have hk2 : 2 ≤ A8.pStar L := by unfold A8.pStar; omega
  have hk2R : (2 : ℝ) ≤ (A8.pStar L : ℝ) := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < (A8.pStar L : ℝ) := by linarith
  by_cases hb : 0 ≤ w 1
  · -- Case `b ≥ 0`: Eq. (16)
    have h16 : coordA w / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * S₀ ≤
        logit w 0 1 := by
      have ha : w 0 = probeLogit L w - (A8.pStar L : ℝ) * w 1 := by unfold probeLogit logit; simp; ring
      have hkb : (A8.pStar L : ℝ) * w 1 ≤ coordA w + probeLogit L w - S₀ := by
        unfold coordS at hS; linarith
      have hh : logit w 0 1 = probeLogit L w + coordA w - ((A8.pStar L : ℝ) - 1) * w 1 := by
        unfold probeLogit logit coordA; simp; ring
      rw [hh]
      have hmul : (A8.pStar L : ℝ) *
          (coordA w / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * S₀) =
          coordA w + ((A8.pStar L : ℝ) - 1) * S₀ := by field_simp
      have hmul2 : (A8.pStar L : ℝ) * (probeLogit L w + coordA w - ((A8.pStar L : ℝ) - 1) * w 1) =
          (A8.pStar L : ℝ) * probeLogit L w + (A8.pStar L : ℝ) * coordA w -
            ((A8.pStar L : ℝ) - 1) * ((A8.pStar L : ℝ) * w 1) := by ring
      have hineq : coordA w + ((A8.pStar L : ℝ) - 1) * S₀ ≤
          (A8.pStar L : ℝ) * probeLogit L w + (A8.pStar L : ℝ) * coordA w -
            ((A8.pStar L : ℝ) - 1) * ((A8.pStar L : ℝ) * w 1) := by nlinarith
      nlinarith
    have hd_pos : 0 < w 2 := by unfold coordA at hA; linarith
    have hall : ∀ p c : ℕ, 1 ≤ c → lb ≤ logit w p c := by
      intro p c hc1
      have hident : logit w p c = logit w 0 1 + (p : ℝ) * w 1 + ((c : ℝ) - 1) * w 2 := by
        unfold logit; simp; ring
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hc0 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
        linarith
      have hle_lb : lb ≤ coordA w / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * S₀ :=
        min_le_left _ _
      rw [hident]
      nlinarith
    exact ⟨fun c hc1 _ => hall (c - 1) c hc1, fun c hc1 _ => hall (c + 1) c hc1⟩
  · -- Case `b < 0`: Eq. (17)
    push Not at hb
    let B : ℝ := -w 1
    have hB_pos : 0 < B := by dsimp only [B]; linarith
    have ha : w 0 = probeLogit L w + (A8.pStar L : ℝ) * B := by
      unfold probeLogit logit; dsimp only [B]; simp; ring
    have hkB : (A8.pStar L : ℝ) * B ≤ coordA w - probeLogit L w - R₀ := by
      unfold coordR at hR; linarith
    let D : ℝ := w 1 + w 2
    have hD_ge : R₀ ≤ D := by
      have hD_eq : D = coordR w + probeLogit L w + ((A8.pStar L : ℝ) - 2) * B := by
        unfold coordR coordA probeLogit logit; dsimp only [D, B]; simp; ring
      rw [hD_eq]
      nlinarith
    have hq1_ge : coordA w / 2 - |R₀| / 2 ≤ logit w 2 1 := by
      have hq1_eq : logit w 2 1 = probeLogit L w + coordA w + ((A8.pStar L : ℝ) - 3) * B := by
        unfold probeLogit logit coordA; dsimp only [B]; norm_num; ring
      rw [hq1_eq]
      have habs : -|R₀| ≤ R₀ := neg_abs_le R₀
      by_cases hk3 : 3 ≤ A8.pStar L
      · have hk3R : (3 : ℝ) ≤ (A8.pStar L : ℝ) := by exact_mod_cast hk3
        have : 0 ≤ |R₀| := abs_nonneg R₀
        nlinarith
      · have hk_eq2 : (A8.pStar L : ℝ) = 2 := by
          have : A8.pStar L = 2 := by omega
          exact_mod_cast this
        rw [hk_eq2] at hkB ⊢
        linarith
    have hqc_ge : ∀ c, 1 ≤ c → c < L → coordA w / 2 - (L : ℝ) * |R₀| ≤ logit w (c + 1) c := by
      intro c hc1 hcL
      have hqc_eq : logit w (c + 1) c = logit w 2 1 + ((c : ℝ) - 1) * D := by
        unfold logit; dsimp only [D]; push_cast; ring
      rw [hqc_eq]
      have hc0 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
        linarith
      have hcm1_le : (c : ℝ) - 1 ≤ (L : ℝ) - 1 := by
        have : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hcL
        linarith
      have habs : -|R₀| ≤ R₀ := neg_abs_le R₀
      have hR0_abs : 0 ≤ |R₀| := abs_nonneg R₀
      have hterm : -((c : ℝ) - 1) * |R₀| ≤ ((c : ℝ) - 1) * D := by nlinarith
      nlinarith
    have hlb_le : lb ≤ coordA w / 2 - (L : ℝ) * |R₀| := min_le_right _ _
    constructor
    · intro c hc1 hcL
      by_cases hlt : c < L
      · have hlc_eq : logit w (c - 1) c = logit w (c + 1) c + 2 * B := by
          unfold logit; dsimp only [B]
          have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
            rw [Nat.cast_sub hc1]; simp
          rw [hcast]; push_cast; ring
        linarith [hqc_ge c hc1 hlt]
      · have hceq : c = L := by omega
        rw [hceq]
        have hlL_eq : logit w (L - 1) L = logit w L (L - 1) + coordA w := by
          unfold logit coordA
          have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
          rw [hcast]; ring
        have hqLm1 := hqc_ge (L - 1) (by omega) (by omega)
        have heq : L - 1 + 1 = L := by omega
        rw [heq] at hqLm1
        linarith
    · intro c hc1 hcL
      exact le_trans hlb_le (hqc_ge c hc1 hcL)

/-! ### Section 7: Theorem 1 (Pointwise Eventual Negative Probe & Gaussian Limit Zero) -/

/-- **Theorem 1 (Deterministic trajectory version)**: For every `L ≥ 4`, `ε ∈ (0, 1]`,
and every gradient-flow trajectory `w` from any finite initial vector `w(0) ∈ ℝ³`,
the test-state logit satisfies `a(t) + ⌈L/2⌉ b(t) < 0` for all sufficiently large `t`. -/
theorem o87_eventual_neg_probe {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) :
    ∀ᶠ t in atTop, probeLogit L (w t) < 0 := by
  have hL1 : 1 ≤ L := by omega
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  -- `hnot : ∀ T, ∃ t ≥ T, 0 ≤ probeLogit L (w t)`
  have hA_top := A_tendsto_atTop hL1 hε0 hε1 hw
  -- Show that every adjacent logit tends to `+∞` (cannot tend to `-∞` by Section 6)
  have hlb_top : Tendsto
      (fun t => min
        (coordA (w t) / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * coordS (w 0))
        (coordA (w t) / 2 - (L : ℝ) * |coordR (w 0)|)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hkpos : (0 : ℝ) < (A8.pStar L : ℝ) := by exact_mod_cast (by unfold A8.pStar; omega : 0 < A8.pStar L)
    let M₁ : ℝ := (A8.pStar L : ℝ) * (M - (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * coordS (w 0))
    let M₂ : ℝ := 2 * (M + (L : ℝ) * |coordR (w 0)|)
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp hA_top) (max M₁ M₂)
    refine ⟨T, fun t ht => le_min ?_ ?_⟩
    · have h1 : M₁ ≤ coordA (w t) := le_trans (le_max_left _ _) (hT t ht)
      have hdiv : M - (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * coordS (w 0) ≤
          coordA (w t) / (A8.pStar L : ℝ) := by
        rw [le_div_iff₀ hkpos]; linarith
      linarith
    · have h2 : M₂ ≤ coordA (w t) := le_trans (le_max_right _ _) (hT t ht)
      linarith
  -- Extract `T_A` such that `coordA (w t) > 0` and `lb(t) ≥ 1` for all `t ≥ T_A`
  obtain ⟨TA, hTA⟩ := (tendsto_atTop_atTop.mp hA_top) 1
  obtain ⟨Tlb, hTlb⟩ := (tendsto_atTop_atTop.mp hlb_top) 1
  have hL_adj : ∀ c, 1 ≤ c → c ≤ L → Tendsto (fun t => logit (w t) (c - 1) c) atTop atTop := by
    intro c hc1 hcL
    rcases left_adj_tendsto_atTop_or_atBot hL1 hε0 hε1 hw hc1 hcL with htop | hbot
    · exact htop
    · exfalso
      obtain ⟨Tb, hTb⟩ := (tendsto_atTop_atBot.mp hbot) 0
      obtain ⟨t, ht, hPt⟩ := hnot (max 0 (max TA (max Tlb Tb)))
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have htA : TA ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have htlb : Tlb ≤ t := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
      have htb : Tb ≤ t := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
      have hAt : 0 < coordA (w t) := lt_of_lt_of_le zero_lt_one (hTA t htA)
      have hge := (adj_logits_ge_of_probe_nonneg hL (w t) hAt
        (R_ge_init hL1 hε0 hε1 hw ht0) (S_ge_init hL1 hε0 hε1 hw ht0) hPt).1 c hc1 hcL
      have hlb1 : 1 ≤ min
          (coordA (w t) / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * coordS (w 0))
          (coordA (w t) / 2 - (L : ℝ) * |coordR (w 0)|) := hTlb t htlb
      have hle0 : logit (w t) (c - 1) c ≤ 0 := hTb t htb
      linarith
  have hR_adj : ∀ c, 1 ≤ c → c < L → Tendsto (fun t => logit (w t) (c + 1) c) atTop atTop := by
    intro c hc1 hcL
    rcases right_adj_tendsto_atTop_or_atBot hL1 hε0 hε1 hw hc1 hcL with htop | hbot
    · exact htop
    · exfalso
      obtain ⟨Tb, hTb⟩ := (tendsto_atTop_atBot.mp hbot) 0
      obtain ⟨t, ht, hPt⟩ := hnot (max 0 (max TA (max Tlb Tb)))
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have htA : TA ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have htlb : Tlb ≤ t := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
      have htb : Tb ≤ t := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
      have hAt : 0 < coordA (w t) := lt_of_lt_of_le zero_lt_one (hTA t htA)
      have hge := (adj_logits_ge_of_probe_nonneg hL (w t) hAt
        (R_ge_init hL1 hε0 hε1 hw ht0) (S_ge_init hL1 hε0 hε1 hw ht0) hPt).2 c hc1 hcL
      have hlb1 : 1 ≤ min
          (coordA (w t) / (A8.pStar L : ℝ) + (((A8.pStar L : ℝ) - 1) / (A8.pStar L : ℝ)) * coordS (w 0))
          (coordA (w t) / 2 - (L : ℝ) * |coordR (w 0)|) := hTlb t htlb
      have hle0 : logit (w t) (c + 1) c ≤ 0 := hTb t htb
      linarith
  exact not_all_adj_tendsto_atTop hL hε0 hε1 hw hL_adj hR_adj

/-- The event of positive probe logit `{w₀ : W | 0 < probeLogit L (gradFlow ... w₀ t)}`
at time `t ≥ 0`. -/
def posProbeSet {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) : Set W :=
  {w₀ : W | 0 < probeLogit L (gradFlow hL hε0 hε1 w₀ t)}

lemma isOpen_posProbeSet {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    IsOpen (posProbeSet hL hε0 hε1 t) := by
  have hcont : Continuous (fun w₀ : W => probeLogit L (gradFlow hL hε0 hε1 w₀ t)) := by
    have hf := gradFlow_continuous_init hL hε0 hε1 ht
    have hfun : (fun w₀ : W => probeLogit L (gradFlow hL hε0 hε1 w₀ t)) =
        fun w₀ => gradFlow hL hε0 hε1 w₀ t 0 + (A8.pStar L : ℝ) * gradFlow hL hε0 hε1 w₀ t 1 := by
      ext w₀; unfold probeLogit logit; simp; ring
    rw [hfun]
    exact ((continuous_apply 0).comp hf).add (continuous_const.mul ((continuous_apply 1).comp hf))
  exact isOpen_lt continuous_const hcont

lemma measurableSet_posProbeSet {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (posProbeSet hL hε0 hε1 t) :=
  (isOpen_posProbeSet hL hε0 hε1 ht).measurableSet

/-- Generalization probability `q^{RL}_ε(t; μ, L) = μ({w₀ | a(t) + ⌈L/2⌉ b(t) > 0})`
under an arbitrary probability law `μ` on `W = ℝ³`. -/
def qRLOfLaw {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (μ : Measure W) (t : ℝ) : ℝ :=
  (μ (posProbeSet hL hε0 hε1 t)).toReal

/-- Standard MAIS-O87 generalization probability `q^{RL}_ε(t; σ, L)` under the Gaussian
initialization `w(0) ~ N(0, σ² I₃)` (`MAIS.O83.initMeasureU1 σ`). -/
def qRL {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σ : ℝ) (t : ℝ) : ℝ :=
  qRLOfLaw hL hε0 hε1 (MAIS.O83.initMeasureU1 σ) t

/-- **Theorem 1 (Any probability law on `ℝ³`)**: For every `L ≥ 4`, `ε ∈ (0, 1]`, and any
probability measure `μ` on `W = ℝ³`, `lim_{t → +∞} q^{RL}_ε(t; μ, L) = 0`. -/
theorem o87_prob_tendsto_zero_any_law {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (μ : Measure W) [IsProbabilityMeasure μ] :
    Tendsto (qRLOfLaw (by omega : 1 ≤ L) hε0 hε1 μ) atTop (𝓝 0) := by
  have hL1 : 1 ≤ L := by omega
  let F : ℝ → W → ℝ := fun t => (posProbeSet hL1 hε0 hε1 t).indicator (1 : W → ℝ)
  have hEq : ∀ᶠ t in atTop, qRLOfLaw hL1 hε0 hε1 μ t = ∫ w₀, F t w₀ ∂μ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold qRLOfLaw F
    rw [integral_indicator_one (measurableSet_posProbeSet hL1 hε0 hε1 ht)]
    rfl
  have hlim_int : Tendsto (fun t => ∫ w₀, F t w₀ ∂μ) atTop (𝓝 (∫ _w₀ : W, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (aestronglyMeasurable_const).indicator (measurableSet_posProbeSet hL1 hε0 hε1 ht)
    · filter_upwards with t
      filter_upwards with w₀
      simp only [F, Real.norm_eq_abs]
      by_cases hmem : w₀ ∈ posProbeSet hL1 hε0 hε1 t
      · simp [hmem]
      · simp [hmem]
    · exact integrable_const (1 : ℝ)
    · filter_upwards with w₀
      have hneg := o87_eventual_neg_probe hL hε0 hε1 (gradFlow_isGradFlow hL1 hε0 hε1 w₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hneg] with t ht
      have hnot : w₀ ∉ posProbeSet hL1 hε0 hε1 t := by
        simp only [posProbeSet, Set.mem_ofPred_eq, not_lt]
        exact le_of_lt ht
      simp [F, hnot]
  rw [integral_zero] at hlim_int
  exact hlim_int.congr' (hEq.mono fun _ h => h.symm)

/-- **Theorem 1 (Gaussian initialization `N(0, σ² I₃)`)**:
For every `L ≥ 4`, `ε ∈ (0, 1]`, and `σ > 0`, `lim_{t → +∞} q^{RL}_ε(t; σ, L) = 0`. -/
theorem o87_prob_tendsto_zero {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σ : ℝ) :
    Tendsto (qRL (by omega : 1 ≤ L) hε0 hε1 σ) atTop (𝓝 0) :=
  o87_prob_tendsto_zero_any_law hL hε0 hε1 (MAIS.O83.initMeasureU1 σ)

/-- **Refutation of MAIS-O87**: No uniform positive lower bound `(ε̄, δ)` exists for
`q^{RL}_ε(t; σ, L)`. For every `L ≥ 4` and `σ : ℝ`, there do not exist `ε̄ > 0` and `δ > 0`
such that for all `ε ∈ (0, min ε̄ 1]`, `q^{RL}_ε(t; σ, L) ≥ δ` holds for arbitrarily large `t`. -/
theorem o87_no_uniform_lower_bound {L : ℕ} (hL : 4 ≤ L) (σ : ℝ) :
    ¬ ∃ (εbar δ : ℝ), 0 < εbar ∧ 0 < δ ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1), ε ≤ εbar →
        ∀ T : ℝ, ∃ t ≥ T, δ ≤ qRL (by omega : 1 ≤ L) hε0 hε1 σ t := by
  rintro ⟨εbar, δ, hεbar, hδ, hclaim⟩
  let ε : ℝ := min εbar 1
  have hε0 : 0 < ε := lt_min hεbar zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hlim := o87_prob_tendsto_zero hL hε0 hε1 σ
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨T, hT⟩ := hlim δ hδ
  obtain ⟨t, ht, hge⟩ := hclaim ε hε0 hε1 (min_le_left _ _) T
  have hlt := hT t ht
  rw [Real.dist_eq, sub_zero] at hlt
  have hq0 : 0 ≤ qRL (by omega : 1 ≤ L) hε0 hε1 σ t := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hq0] at hlt
  linarith

end

end MAIS.O87
