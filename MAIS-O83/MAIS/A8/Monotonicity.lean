import MAIS.A8.StandardFamily

/-!
# Pathwise Probe-Logit Monotonicity for MAIS-A8 Zero-Diversity Training

Proves Step 1 of the MAIS-O83 / MAIS-O82 resolution:
- Every training input has strictly positive inner product `1 + p · ⌈L/2⌉ ≥ 1` with the probe input.
- Every per-neuron probe contribution `a_j [u_j · x*]_+` is nondecreasing under every discrete
  gradient descent step, for every step size `η ≥ 0` and every initialization `θ₀`.
- Consequently, the probe logit `f_{θ_k}(x*)` is nondecreasing in `k`, and the negative/nonpositive
  probe-logit events are nested decreasing in `k`.
-/

namespace MAIS.A8

noncomputable section

/-- Geometric inner product identity `x_p · x* = 1 + p · p*`. -/
lemma dot3_xTrain_xStar (L p : ℕ) :
    dot3 (xTrain L p) (xStar L) = 1 + (p : ℝ) * (pStar L : ℝ) := by
  unfold xTrain xStar xAbs
  rw [dot3_eq]
  simp

/-- Every training input has inner product at least `1` (hence strictly positive) with `x*`. -/
lemma dot3_xTrain_xStar_ge_one (L p : ℕ) :
    1 ≤ dot3 (xTrain L p) (xStar L) := by
  rw [dot3_xTrain_xStar]
  have hp : (0 : ℝ) ≤ (p : ℝ) * (pStar L : ℝ) := by positivity
  linarith

lemma dot3_xTrain_xStar_pos (L p : ℕ) :
    0 < dot3 (xTrain L p) (xStar L) :=
  lt_of_lt_of_le zero_lt_one (dot3_xTrain_xStar_ge_one L p)

lemma lambdaWeight_pos {L : ℕ} (hL : 1 ≤ L) {m : ℕ} (θ : Params m) (p : Fin L) :
    0 < lambdaWeight L θ p := by
  unfold lambdaWeight
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  positivity

lemma lambdaWeight_nonneg {L : ℕ} (hL : 1 ≤ L) {m : ℕ} (θ : Params m) (p : Fin L) :
    0 ≤ lambdaWeight L θ p :=
  le_of_lt (lambdaWeight_pos hL θ p)

lemma A_coeff_nonneg {L : ℕ} (hL : 1 ≤ L) {m : ℕ} (θ : Params m) (j : Fin m) :
    0 ≤ A_coeff L θ j := by
  unfold A_coeff
  refine Finset.sum_nonneg fun p _ => ?_
  exact mul_nonneg (lambdaWeight_nonneg hL θ p) (relu_nonneg _)

/-- Probe-projected hidden-weight update coefficient `C_j(θ) = B_j(θ) · x*`. -/
def C_coeff (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) : ℝ :=
  dot3 (B_vec L θ j) (xStar L)

lemma C_coeff_eq (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) :
    C_coeff L θ j =
      ∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) *
        dot3 (xTrain L p.1) (xStar L) := by
  unfold C_coeff B_vec
  rw [dot3_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  simpa only [mul_assoc] using
    dot3_smul_left (lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)))
      (xTrain L p.1) (xStar L)

lemma C_coeff_nonneg {L : ℕ} (hL : 1 ≤ L) {m : ℕ} (θ : Params m) (j : Fin m) :
    0 ≤ C_coeff L θ j := by
  rw [C_coeff_eq]
  refine Finset.sum_nonneg fun p _ => ?_
  exact mul_nonneg
    (mul_nonneg (lambdaWeight_nonneg hL θ p) (reluDeriv_nonneg _))
    (le_of_lt (dot3_xTrain_xStar_pos L p.1))

lemma probe_preact_step (L : ℕ) (η : ℝ) {m : ℕ} (θ : Params m) (j : Fin m) :
    dot3 ((gdStep L η θ).2 j) (xStar L) =
      dot3 (θ.2 j) (xStar L) + η * θ.1 j * C_coeff L θ j := by
  unfold gdStep C_coeff
  dsimp only
  rw [dot3_add_left]
  congr 1
  simpa only [mul_assoc] using dot3_smul_left (η * θ.1 j) (B_vec L θ j) (xStar L)

/-- Lemma 4 (One-step per-neuron monotonicity): for any `a, r ∈ ℝ` and `A, C, η ≥ 0`,
`(a + η A) [r + η a C]_+ ≥ a [r]_+`. Covers all four sign cases including `r = 0` and `r⁺ = 0`. -/
theorem one_step_monotonicity (a r A C η : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 ≤ η) :
    a * relu r ≤ (a + η * A) * relu (r + η * a * C) := by
  set r' : ℝ := r + η * a * C
  set a' : ℝ := a + η * A
  by_cases hr : r ≤ 0
  · rw [relu_of_nonpos hr, mul_zero]
    by_cases hr' : r' ≤ 0
    · rw [relu_of_nonpos hr', mul_zero]
    · push Not at hr'
      rw [relu_of_pos hr']
      have hdiff : 0 < η * a * C := by linarith
      have ha : 0 < a := by
        by_contra hna
        push Not at hna
        have h1 : η * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη hna
        have h2 : η * a * C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hC
        linarith
      have ha' : 0 ≤ a' := by
        have : 0 ≤ η * A := mul_nonneg hη hA
        linarith
      exact mul_nonneg ha' (le_of_lt hr')
  · push Not at hr
    rw [relu_of_pos hr]
    by_cases hr' : r' ≤ 0
    · rw [relu_of_nonpos hr', mul_zero]
      have hdiff : η * a * C < 0 := by linarith
      have ha : a < 0 := by
        by_contra hna
        push Not at hna
        have h1 : 0 ≤ η * a * C := mul_nonneg (mul_nonneg hη hna) hC
        linarith
      nlinarith
    · push Not at hr'
      rw [relu_of_pos hr']
      have hdiff : a' * r' - a * r = η * a ^ 2 * C + η * A * r' := by
        dsimp [a', r']
        ring
      have hterm1 : 0 ≤ η * a ^ 2 * C := by positivity
      have hterm2 : 0 ≤ η * A * r' := mul_nonneg (mul_nonneg hη hA) (le_of_lt hr')
      linarith

/-- Per-neuron probe contribution is nondecreasing in one discrete GD step. -/
theorem neuron_probe_step_mono {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ : Params m) (j : Fin m) :
    θ.1 j * relu (dot3 (θ.2 j) (xStar L)) ≤
      (gdStep L η θ).1 j * relu (dot3 ((gdStep L η θ).2 j) (xStar L)) := by
  rw [probe_preact_step]
  exact one_step_monotonicity (θ.1 j) (dot3 (θ.2 j) (xStar L))
    (A_coeff L θ j) (C_coeff L θ j) η
    (A_coeff_nonneg hL θ j) (C_coeff_nonneg hL θ j) hη

/-- Full-network probe logit is nondecreasing in one discrete GD step. -/
theorem probe_logit_step_mono {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ : Params m) :
    evalNet θ (xStar L) ≤ evalNet (gdStep L η θ) (xStar L) := by
  unfold evalNet
  exact Finset.sum_le_sum fun j _ => neuron_probe_step_mono hL hη θ j

/-- Along every trajectory, the probe logit is monotone nondecreasing in step index `k`. -/
theorem probe_logit_traj_mono {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ₀ : Params m) :
    Monotone (fun k => evalNet (trajectory L η θ₀ k) (xStar L)) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [trajectory_succ]
  exact probe_logit_step_mono hL hη (trajectory L η θ₀ k)

/-- The strict negative probe-logit events `{f_{θ_k}(x*) < 0}` are nested decreasing in `k`. -/
theorem neg_event_antitone {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) :
    Antitone (fun k => {θ₀ : Params m | evalNet (trajectory L η θ₀ k) (xStar L) < 0}) := by
  intro k₁ k₂ hk θ₀ hθ₀
  exact lt_of_le_of_lt (probe_logit_traj_mono hL hη θ₀ hk) hθ₀

/-- The weak nonpositive probe-logit events `{f_{θ_k}(x*) ≤ 0}` are nested decreasing in `k`. -/
theorem nonpos_event_antitone {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) :
    Antitone (fun k => {θ₀ : Params m | evalNet (trajectory L η θ₀ k) (xStar L) ≤ 0}) := by
  intro k₁ k₂ hk θ₀ hθ₀
  exact le_trans (probe_logit_traj_mono hL hη θ₀ hk) hθ₀

end

end MAIS.A8
