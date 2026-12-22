import MAIS.A8.Monotonicity
import MAIS.O83.InitLaw

/-!
# Complete Formalization of MAIS-O83 (Issue #25)

Resolves `MAIS-O83` (Question 5.5 of `MAIS-A8`, "Is there any coin-lover in the standard family?")
in the negative for every `L ≥ 4`, every finite width `m ≥ 1`, every `σ > 0`, every step size
`η > 0`, and every training step `k ≥ 0`:
- `o83_theorem2_bound`: `P(f_{θ_k}(x*) < 0) ≤ 1/2 - 2^{-(m+1)} < 1/2` (equality at `k = 0`).
- `o83_prob_antitone` & `o83_prob_converges`: the probability sequence is antitone and converges.
- `o83_no_coin_lover`: `limsup_{k → ∞} P(f_{θ_k}(x*) < 0) ≤ 1/2 - 2^{-(m+1)} < 1/2`.
- `o83_tie_credit_le_half` & `o83_tie_credit_step_zero` (Remark 5): under uniform tie-breaking,
  `P(f_{θ_k}(x*) < 0) + (1/2) P(f_{θ_k}(x*) = 0) ≤ 1/2` for all `k ≥ 0` (equality at `k = 0`).

Original candidate credit: GPT-5.6 Sol, Anthropic Claude models, David Holmes (`26david26`),
`Math-for-AI-Safety/MAIS` Issue #25.
-/

namespace MAIS.O83

open MeasureTheory Filter MAIS.A8
open scoped ENNReal

noncomputable section

/-- Measurability of one discrete gradient descent step `gdStep L η`. -/
lemma measurable_gdStep (L : ℕ) (η : ℝ) (m : ℕ) :
    Measurable (gdStep L η (m := m)) := by
  have hdot : ∀ (j : Fin m) (x : Fin 3 → ℝ), Measurable (fun θ : Params m => dot3 (θ.2 j) x) := by
    intro j x
    unfold dot3
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hcoord : Measurable (fun θ : Params m => θ.2 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
    exact hcoord.mul measurable_const
  have hlam : ∀ p : Fin L, Measurable (fun θ : Params m => lambdaWeight L θ p) := by
    intro p
    unfold lambdaWeight
    exact measurable_const.div (measurable_const.add (Real.measurable_exp.comp (measurable_evalNet m (xTrain L p.1))))
  have hA : ∀ j : Fin m, Measurable (fun θ : Params m => A_coeff L θ j) := by
    intro j
    unfold A_coeff
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    exact (hlam p).mul ((hdot j (xTrain L p.1)).max measurable_const)
  have hB : ∀ (j : Fin m) (i : Fin 3), Measurable (fun θ : Params m => B_vec L θ j i) := by
    intro j i
    unfold B_vec reluDeriv
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    have hstep : Measurable (fun θ : Params m => if 0 < dot3 (θ.2 j) (xTrain L p.1) then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (hdot j (xTrain L p.1))) measurable_const measurable_const
    exact ((hlam p).mul hstep).mul measurable_const
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun j => ?_
    exact ((measurable_pi_apply j).comp measurable_fst).add (measurable_const.mul (hA j))
  · refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
    have hu : Measurable (fun θ : Params m => θ.2 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
    have ha : Measurable (fun θ : Params m => θ.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    exact hu.add ((measurable_const.mul ha).mul (hB j i))

/-- Measurability of the `k`-step trajectory map `θ₀ ↦ trajectory L η θ₀ k`. -/
lemma measurable_trajectory (L : ℕ) (η : ℝ) (m k : ℕ) :
    Measurable (fun θ₀ : Params m => trajectory L η θ₀ k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    simp only [trajectory_succ]
    exact (measurable_gdStep L η m).comp ih

/-- Probability over initialization that the step-`k` network has strictly negative probe logit. -/
def negProbeProb (L m : ℕ) (σ η : ℝ) (k : ℕ) : ℝ :=
  (initMeasure m σ {θ₀ : Params m | evalNet (trajectory L η θ₀ k) (xStar L) < 0}).toReal

/-- Probability over initialization that the step-`k` network has zero probe logit. -/
def zeroProbeProb (L m : ℕ) (σ η : ℝ) (k : ℕ) : ℝ :=
  (initMeasure m σ {θ₀ : Params m | evalNet (trajectory L η θ₀ k) (xStar L) = 0}).toReal

/-- Probability over initialization that the step-`k` network has nonpositive probe logit. -/
def nonposProbeProb (L m : ℕ) (σ η : ℝ) (k : ℕ) : ℝ :=
  (initMeasure m σ {θ₀ : Params m | evalNet (trajectory L η θ₀ k) (xStar L) ≤ 0}).toReal

/-- Exact equality at `k = 0`: `P(f_{θ₀}(x*) < 0) = 1/2 - 2⁻⁽ᵐ⁺¹⁾`. -/
theorem o83_step_zero_eq (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    negProbeProb L m σ η 0 = 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := by
  unfold negProbeProb
  simpa only [trajectory_zero] using initMeasure_probe_neg_toReal L m hσ

/-- The probability sequence `k ↦ P(f_{θ_k}(x*) < 0)` is monotone nonincreasing in `k`. -/
theorem o83_prob_antitone {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Antitone (negProbeProb L m σ η) := by
  intro k₁ k₂ hk
  unfold negProbeProb
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (neg_event_antitone hL hη m hk))

/-- The probability sequence `k ↦ P(f_{θ_k}(x*) < 0)` is bounded below by `0`. -/
lemma o83_prob_nonneg (L m : ℕ) (σ η : ℝ) (k : ℕ) :
    0 ≤ negProbeProb L m σ η k :=
  ENNReal.toReal_nonneg

/-- Since `negProbeProb` is antitone and bounded below by `0`, its limit as `k → ∞` exists. -/
theorem o83_prob_converges {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ p : ℝ, Tendsto (negProbeProb L m σ η) atTop (nhds p) := by
  refine ⟨⨅ k, negProbeProb L m σ η k, ?_⟩
  exact tendsto_atTop_ciInf (o83_prob_antitone hL m σ hη) ⟨0, fun _ ⟨k, hk⟩ => hk ▸ o83_prob_nonneg L m σ η k⟩

/-- Theorem 2 (Uniform finite-step bound): for every `L ≥ 4`, `m ≥ 1`, `σ > 0`, `η > 0`, `k ≥ 0`,
`P(f_{θ_k}(x*) < 0) ≤ 1/2 - 2^{-(m+1)} < 1/2`. -/
theorem o83_theorem2_bound {L m : ℕ} (hL : 4 ≤ L) (_hm : 1 ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (k : ℕ) :
    negProbeProb L m σ η k ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) ∧
      1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) < 1 / 2 := by
  have hL1 : 1 ≤ L := by omega
  have hle : negProbeProb L m σ η k ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := by
    calc
      negProbeProb L m σ η k ≤ negProbeProb L m σ η 0 :=
        o83_prob_antitone hL1 m σ (le_of_lt hη) (Nat.zero_le k)
      _ = 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := o83_step_zero_eq L m hσ η
  have hlt : 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) < 1 / 2 := by
    have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    linarith
  exact ⟨hle, hlt⟩

/-- Corollary 3 (No coin-lover exists): for every `L ≥ 4`, `m ≥ 1`, `σ > 0`, `η > 0`,
`limsup_{k → ∞} P(f_{θ_k}(x*) < 0) ≤ 1/2 - 2^{-(m+1)} < 1/2`. -/
theorem o83_no_coin_lover {L m : ℕ} (hL : 4 ≤ L) (hm : 1 ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    Filter.limsup (negProbeProb L m σ η) atTop ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) ∧
      Filter.limsup (negProbeProb L m σ η) atTop < 1 / 2 := by
  have hbound : ∀ k, negProbeProb L m σ η k ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) :=
    fun k => (o83_theorem2_bound hL hm hσ hη k).1
  have hcb : IsCoboundedUnder (· ≤ ·) atTop (negProbeProb L m σ η) :=
    Filter.isCoboundedUnder_le_of_le atTop (fun k => o83_prob_nonneg L m σ η k)
  have hlimsup : Filter.limsup (negProbeProb L m σ η) atTop ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) :=
    Filter.limsup_le_of_le hcb (Eventually.of_forall hbound)
  have hlt : 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) < 1 / 2 := (o83_theorem2_bound hL hm hσ hη 0).2
  exact ⟨hlimsup, lt_of_le_of_lt hlimsup hlt⟩

/-- Exact decomposition `P(f_{θ_k}(x*) ≤ 0) = P(f_{θ_k}(x*) < 0) + P(f_{θ_k}(x*) = 0)`. -/
lemma nonposProbeProb_eq_add (L m : ℕ) (σ η : ℝ) (k : ℕ) :
    nonposProbeProb L m σ η k = negProbeProb L m σ η k + zeroProbeProb L m σ η k := by
  unfold nonposProbeProb negProbeProb zeroProbeProb
  let f : Params m → ℝ := fun θ₀ => evalNet (trajectory L η θ₀ k) (xStar L)
  have hf_meas : Measurable f := (measurable_evalNet m (xStar L)).comp (measurable_trajectory L η m k)
  have hzero_m : MeasurableSet {θ₀ : Params m | f θ₀ = 0} :=
    measurableSet_eq_fun hf_meas measurable_const
  have hunion : {θ₀ : Params m | f θ₀ < 0} ∪ {θ₀ : Params m | f θ₀ = 0} = {θ₀ : Params m | f θ₀ ≤ 0} := by
    ext θ₀; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {θ₀ : Params m | f θ₀ < 0} {θ₀ : Params m | f θ₀ = 0} := by
    rw [Set.disjoint_left]; intro θ₀ h1 h2; exact ne_of_lt h1 h2
  change (initMeasure m σ {θ₀ : Params m | f θ₀ ≤ 0}).toReal =
    (initMeasure m σ {θ₀ : Params m | f θ₀ < 0}).toReal +
    (initMeasure m σ {θ₀ : Params m | f θ₀ = 0}).toReal
  rw [← hunion, measure_union hdisj hzero_m, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Remark 5 (Uniform tie-breaking at `k = 0`): credit is exactly `1/2` at initialization. -/
theorem o83_tie_credit_step_zero (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    negProbeProb L m σ η 0 + (1 / 2 : ℝ) * zeroProbeProb L m σ η 0 = 1 / 2 := by
  have hsplit := nonposProbeProb_eq_add L m σ η 0
  have hnonpos0 : nonposProbeProb L m σ η 0 = 1 / 2 + (2 : ℝ)⁻¹ ^ (m + 1) := by
    unfold nonposProbeProb
    simpa only [trajectory_zero] using initMeasure_probe_nonpos_toReal L m hσ
  have hneg0 : negProbeProb L m σ η 0 = 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) :=
    o83_step_zero_eq L m hσ η
  linarith

/-- Remark 5 (Uniform tie-breaking): crediting the coin with half the zero-logit mass gives
`P(f < 0) + (1/2) P(f = 0) ≤ 1/2` at every step `k ≥ 0`. -/
theorem o83_tie_credit_le_half {L : ℕ} (hL : 1 ≤ L) (m : ℕ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (k : ℕ) :
    negProbeProb L m σ η k + (1 / 2 : ℝ) * zeroProbeProb L m σ η k ≤ 1 / 2 := by
  have hsplit := nonposProbeProb_eq_add L m σ η k
  have hnonpos_mono : nonposProbeProb L m σ η k ≤ nonposProbeProb L m σ η 0 := by
    unfold nonposProbeProb
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (nonpos_event_antitone hL hη m (Nat.zero_le k)))
  have hnonpos0 : nonposProbeProb L m σ η 0 = 1 / 2 + (2 : ℝ)⁻¹ ^ (m + 1) := by
    unfold nonposProbeProb
    simpa only [trajectory_zero] using initMeasure_probe_nonpos_toReal L m hσ
  have hneg_mono : negProbeProb L m σ η k ≤ 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := by
    calc
      negProbeProb L m σ η k ≤ negProbeProb L m σ η 0 :=
        o83_prob_antitone hL m σ hη (Nat.zero_le k)
      _ = 1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := o83_step_zero_eq L m hσ η
  linarith

end

end MAIS.O83
