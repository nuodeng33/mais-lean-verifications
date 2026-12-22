import MAIS.A8.Monotonicity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# MAIS-O82 Step 2: Divergence of the Cumulative Training Residual

Formalizes Lemma 4 of `o82-note.pdf` (MAIS-O82 / Issue #26):
along every full-batch gradient descent trajectory (for every `L ≥ 1`, width `m`,
initialization `θ₀`, and arbitrary step size `η ≥ 0`), the cumulative training
residual `∑_{k < N} R_k` diverges to `+∞`.
-/

namespace MAIS.O82

open MAIS.A8 Filter Topology

noncomputable section

/-- Total training residual `R(θ) = ∑_{p=0}^{L-1} λ_p(θ)`. -/
def residual (L : ℕ) {m : ℕ} (θ : Params m) : ℝ :=
  ∑ p : Fin L, lambdaWeight L θ p

/-- `ℓ₁` norm on `ℝ³` (avoids square roots while giving exact parameter growth bounds). -/
def vecNorm1 (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, |u i|

/-- Combined `ℓ₁` parameter norm `V_j(θ) = |a_j| + ‖u_j‖₁` for neuron `j`. -/
def neuronNorm {m : ℕ} (θ : Params m) (j : Fin m) : ℝ :=
  |θ.1 j| + vecNorm1 (θ.2 j)

/-- Uniform coordinate-sum bound `C_L = 2L + 1` for training inputs `x_p = (1, p, L)`. -/
def trainBound (L : ℕ) : ℝ := 2 * (L : ℝ) + 1

lemma trainBound_pos (L : ℕ) : 0 < trainBound L := by
  unfold trainBound; positivity

private lemma lambdaWeight_nn (L : ℕ) {m : ℕ} (θ : Params m) (p : Fin L) :
    0 ≤ lambdaWeight L θ p := by
  unfold lambdaWeight; positivity

private lemma A_coeff_nn (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) :
    0 ≤ A_coeff L θ j :=
  Finset.sum_nonneg fun p _ => mul_nonneg (lambdaWeight_nn L θ p) (relu_nonneg _)

lemma residual_nonneg (L : ℕ) {m : ℕ} (θ : Params m) : 0 ≤ residual L θ := by
  unfold residual
  exact Finset.sum_nonneg fun p _ => lambdaWeight_nn L θ p

lemma vecNorm1_nonneg (u : Fin 3 → ℝ) : 0 ≤ vecNorm1 u := by
  unfold vecNorm1
  exact Finset.sum_nonneg fun i _ => abs_nonneg (u i)

lemma neuronNorm_nonneg {m : ℕ} (θ : Params m) (j : Fin m) : 0 ≤ neuronNorm θ j := by
  unfold neuronNorm
  linarith [abs_nonneg (θ.1 j), vecNorm1_nonneg (θ.2 j)]

lemma xTrain_coord_nonneg (L : ℕ) (p : Fin L) (i : Fin 3) : 0 ≤ xTrain L p.1 i := by
  fin_cases i <;> simp [xTrain, xAbs]

lemma xTrain_coord_le_trainBound (L : ℕ) (p : Fin L) (i : Fin 3) :
    xTrain L p.1 i ≤ trainBound L := by
  have hp : (p.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt p.2
  fin_cases i <;> simp [xTrain, xAbs, trainBound] <;> linarith

lemma xTrain_sum_le_trainBound (L : ℕ) (p : Fin L) :
    ∑ i : Fin 3, xTrain L p.1 i ≤ trainBound L := by
  have hp : (p.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt p.2
  simp [Fin.sum_univ_three, xTrain, xAbs, trainBound]
  linarith

lemma abs_dot3_xTrain_le (L : ℕ) (u : Fin 3 → ℝ) (p : Fin L) :
    |dot3 u (xTrain L p.1)| ≤ vecNorm1 u * trainBound L := by
  unfold dot3 vecNorm1
  calc
    |∑ i : Fin 3, u i * xTrain L p.1 i|
      ≤ ∑ i : Fin 3, |u i * xTrain L p.1 i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |u i| * xTrain L p.1 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (xTrain_coord_nonneg L p i)]
    _ ≤ ∑ i : Fin 3, |u i| * trainBound L := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (xTrain_coord_le_trainBound L p i) (abs_nonneg _)
    _ = (∑ i : Fin 3, |u i|) * trainBound L := by rw [← Finset.sum_mul]

lemma A_coeff_le (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) :
    A_coeff L θ j ≤ trainBound L * residual L θ * vecNorm1 (θ.2 j) := by
  unfold A_coeff residual
  calc
    ∑ p : Fin L, lambdaWeight L θ p * relu (dot3 (θ.2 j) (xTrain L p.1))
      ≤ ∑ p : Fin L, lambdaWeight L θ p * (vecNorm1 (θ.2 j) * trainBound L) := by
        refine Finset.sum_le_sum fun p _ => ?_
        apply mul_le_mul_of_nonneg_left _ (lambdaWeight_nn L θ p)
        unfold relu
        refine max_le ?_ (mul_nonneg (vecNorm1_nonneg _) (le_of_lt (trainBound_pos L)))
        exact (le_abs_self _).trans (abs_dot3_xTrain_le L (θ.2 j) p)
    _ = trainBound L * (∑ p : Fin L, lambdaWeight L θ p) * vecNorm1 (θ.2 j) := by
        rw [← Finset.sum_mul]; ring

lemma vecNorm1_B_vec_le (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) :
    vecNorm1 (B_vec L θ j) ≤ trainBound L * residual L θ := by
  unfold vecNorm1 B_vec residual
  have hterm : ∀ i : Fin 3,
      |∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i|
      ≤ ∑ p : Fin L, lambdaWeight L θ p * xTrain L p.1 i := by
    intro i
    calc
      |∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i|
        ≤ ∑ p : Fin L, |lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin L, lambdaWeight L θ p * xTrain L p.1 i := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hlam := lambdaWeight_nn L θ p
          have hxi := xTrain_coord_nonneg L p i
          have hrd0 : 0 ≤ reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) := by
            unfold reluDeriv; split_ifs <;> norm_num
          have hrd1 : reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) ≤ 1 := by
            unfold reluDeriv; split_ifs <;> norm_num
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hlam hrd0) hxi)]
          calc
            lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i
              ≤ lambdaWeight L θ p * 1 * xTrain L p.1 i := by
                gcongr
            _ = lambdaWeight L θ p * xTrain L p.1 i := by ring
  calc
    ∑ i : Fin 3, |∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i|
      ≤ ∑ i : Fin 3, ∑ p : Fin L, lambdaWeight L θ p * xTrain L p.1 i :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ p : Fin L, ∑ i : Fin 3, lambdaWeight L θ p * xTrain L p.1 i := Finset.sum_comm
    _ = ∑ p : Fin L, lambdaWeight L θ p * (∑ i : Fin 3, xTrain L p.1 i) := by
        refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p : Fin L, lambdaWeight L θ p * trainBound L := by
        refine Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (xTrain_sum_le_trainBound L p) (lambdaWeight_nn L θ p)
    _ = trainBound L * ∑ p : Fin L, lambdaWeight L θ p := by
        rw [← Finset.sum_mul]; ring

/-- One-step multiplicative growth bound: `V_j(θ') ≤ (1 + η C_L R(θ)) V_j(θ)`. -/
lemma neuronNorm_gdStep_le (L : ℕ) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} (θ : Params m) (j : Fin m) :
    neuronNorm (gdStep L η θ) j ≤ (1 + η * trainBound L * residual L θ) * neuronNorm θ j := by
  have hA_nn : 0 ≤ A_coeff L θ j := A_coeff_nn L θ j
  have hA_le := A_coeff_le L θ j
  have hB_le := vecNorm1_B_vec_le L θ j
  have ha : |(gdStep L η θ).1 j| ≤ |θ.1 j| + η * trainBound L * residual L θ * vecNorm1 (θ.2 j) := by
    simp only [gdStep]
    calc
      |θ.1 j + η * A_coeff L θ j|
        ≤ |θ.1 j| + |η * A_coeff L θ j| := abs_add_le _ _
      _ = |θ.1 j| + η * A_coeff L θ j := by rw [abs_of_nonneg (mul_nonneg hη hA_nn)]
      _ ≤ |θ.1 j| + η * (trainBound L * residual L θ * vecNorm1 (θ.2 j)) := by gcongr
      _ = |θ.1 j| + η * trainBound L * residual L θ * vecNorm1 (θ.2 j) := by ring
  have hu : vecNorm1 ((gdStep L η θ).2 j) ≤
      vecNorm1 (θ.2 j) + η * trainBound L * residual L θ * |θ.1 j| := by
    unfold vecNorm1 gdStep
    calc
      ∑ i : Fin 3, |θ.2 j i + η * θ.1 j * B_vec L θ j i|
        ≤ ∑ i : Fin 3, (|θ.2 j i| + |η * θ.1 j * B_vec L θ j i|) :=
          Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ = (∑ i : Fin 3, |θ.2 j i|) + ∑ i : Fin 3, (η * |θ.1 j|) * |B_vec L θ j i| := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hη]
      _ = vecNorm1 (θ.2 j) + (η * |θ.1 j|) * vecNorm1 (B_vec L θ j) := by
          unfold vecNorm1; rw [← Finset.mul_sum]
      _ ≤ vecNorm1 (θ.2 j) + (η * |θ.1 j|) * (trainBound L * residual L θ) := by
          have h1 : 0 ≤ η * |θ.1 j| := mul_nonneg hη (abs_nonneg _)
          gcongr
      _ = vecNorm1 (θ.2 j) + η * trainBound L * residual L θ * |θ.1 j| := by ring
  unfold neuronNorm
  linarith

/-- Exponential trajectory growth bound:
`V_j(θ_k) ≤ V_j(θ_0) * exp(η C_L ∑_{t < k} R(θ_t))`. -/
lemma neuronNorm_traj_le (L : ℕ) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} (θ₀ : Params m) (j : Fin m) :
    ∀ k : ℕ, neuronNorm (trajectory L η θ₀ k) j ≤
      neuronNorm θ₀ j * Real.exp (η * trainBound L * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t))
  | 0 => by simp [trajectory_zero]
  | k + 1 => by
    rw [trajectory_succ]
    have hstep := neuronNorm_gdStep_le L hη (trajectory L η θ₀ k) j
    have hih := neuronNorm_traj_le L hη θ₀ j k
    have hcoeff_nn : 0 ≤ 1 + η * trainBound L * residual L (trajectory L η θ₀ k) := by
      have := residual_nonneg L (trajectory L η θ₀ k)
      have := trainBound_pos L
      positivity
    have hexp_step : 1 + η * trainBound L * residual L (trajectory L η θ₀ k) ≤
        Real.exp (η * trainBound L * residual L (trajectory L η θ₀ k)) := by
      linarith [Real.add_one_le_exp (η * trainBound L * residual L (trajectory L η θ₀ k))]
    calc
      neuronNorm (gdStep L η (trajectory L η θ₀ k)) j
        ≤ (1 + η * trainBound L * residual L (trajectory L η θ₀ k)) *
            neuronNorm (trajectory L η θ₀ k) j := hstep
      _ ≤ Real.exp (η * trainBound L * residual L (trajectory L η θ₀ k)) *
            (neuronNorm θ₀ j * Real.exp (η * trainBound L * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t))) := by
          exact mul_le_mul hexp_step hih (neuronNorm_nonneg _ _) (Real.exp_nonneg _)
      _ = neuronNorm θ₀ j *
            (Real.exp (η * trainBound L * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) *
             Real.exp (η * trainBound L * residual L (trajectory L η θ₀ k))) := by ring
      _ = neuronNorm θ₀ j *
            Real.exp (η * trainBound L * ∑ t ∈ Finset.range (k + 1), residual L (trajectory L η θ₀ t)) := by
          rw [← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- Lemma 4 (`o82-note.pdf`): the training residual sequence is never summable along any
trajectory (for `L ≥ 1`, any width `m`, any `θ₀`, and any `η ≥ 0`). -/
theorem residual_not_summable {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ₀ : Params m) :
    ¬ Summable (fun k : ℕ => residual L (trajectory L η θ₀ k)) := by
  intro hsum
  set S : ℝ := ∑' t : ℕ, residual L (trajectory L η θ₀ t)
  have hpart_le : ∀ k : ℕ,
      ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t) ≤ S := fun k =>
    hsum.sum_le_tsum (Finset.range k) (fun t _ => residual_nonneg L _)
  set E : ℝ := Real.exp (η * trainBound L * S)
  have hE_pos : 0 < E := Real.exp_pos _
  have hV_le : ∀ (k : ℕ) (j : Fin m), neuronNorm (trajectory L η θ₀ k) j ≤ neuronNorm θ₀ j * E := by
    intro k j
    calc
      neuronNorm (trajectory L η θ₀ k) j
        ≤ neuronNorm θ₀ j * Real.exp (η * trainBound L * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) :=
          neuronNorm_traj_le L hη θ₀ j k
      _ ≤ neuronNorm θ₀ j * E := by
          apply mul_le_mul_of_nonneg_left _ (neuronNorm_nonneg θ₀ j)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hpart_le k) (mul_nonneg hη (le_of_lt (trainBound_pos L))))
  set M : ℝ := (∑ j : Fin m, (neuronNorm θ₀ j * E) ^ 2) * trainBound L
  have heval_le : ∀ (k : ℕ) (p : Fin L), evalNet (trajectory L η θ₀ k) (xTrain L p.1) ≤ M := by
    intro k p
    unfold evalNet
    calc
      ∑ j : Fin m, (trajectory L η θ₀ k).1 j * relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1))
        ≤ ∑ j : Fin m, ((neuronNorm θ₀ j * E) ^ 2 * trainBound L) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hVj := hV_le k j
          have ha_le : |(trajectory L η θ₀ k).1 j| ≤ neuronNorm θ₀ j * E := by
            have : |(trajectory L η θ₀ k).1 j| ≤ neuronNorm (trajectory L η θ₀ k) j := by
              unfold neuronNorm; linarith [vecNorm1_nonneg ((trajectory L η θ₀ k).2 j)]
            exact this.trans hVj
          have hu_le : vecNorm1 ((trajectory L η θ₀ k).2 j) ≤ neuronNorm θ₀ j * E := by
            have : vecNorm1 ((trajectory L η θ₀ k).2 j) ≤ neuronNorm (trajectory L η θ₀ k) j := by
              unfold neuronNorm; linarith [abs_nonneg ((trajectory L η θ₀ k).1 j)]
            exact this.trans hVj
          have hrelu_le : relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1)) ≤
              (neuronNorm θ₀ j * E) * trainBound L := by
            unfold relu
            refine max_le ?_ (mul_nonneg (mul_nonneg (neuronNorm_nonneg θ₀ j) (le_of_lt hE_pos)) (le_of_lt (trainBound_pos L)))
            calc
              dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1)
                ≤ |dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1)| := le_abs_self _
              _ ≤ vecNorm1 ((trajectory L η θ₀ k).2 j) * trainBound L := abs_dot3_xTrain_le L _ p
              _ ≤ (neuronNorm θ₀ j * E) * trainBound L :=
                  mul_le_mul_of_nonneg_right hu_le (le_of_lt (trainBound_pos L))
          have h1 : (trajectory L η θ₀ k).1 j * relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1))
              ≤ |(trajectory L η θ₀ k).1 j| * relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (relu_nonneg _)
          calc
            (trajectory L η θ₀ k).1 j * relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1))
              ≤ |(trajectory L η θ₀ k).1 j| * relu (dot3 ((trajectory L η θ₀ k).2 j) (xTrain L p.1)) := h1
            _ ≤ (neuronNorm θ₀ j * E) * ((neuronNorm θ₀ j * E) * trainBound L) :=
                mul_le_mul ha_le hrelu_le (relu_nonneg _) (mul_nonneg (neuronNorm_nonneg θ₀ j) (le_of_lt hE_pos))
            _ = (neuronNorm θ₀ j * E) ^ 2 * trainBound L := by ring
      _ = M := by rw [← Finset.sum_mul]
  have hres_ge : ∀ k : ℕ, 1 / (1 + Real.exp M) ≤ residual L (trajectory L η θ₀ k) := by
    intro k
    unfold residual lambdaWeight
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    calc
      1 / (1 + Real.exp M)
        = ∑ _p : Fin L, (1 / (L : ℝ)) / (1 + Real.exp M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ ∑ p : Fin L, (1 / (L : ℝ)) / (1 + Real.exp (evalNet (trajectory L η θ₀ k) (xTrain L p.1))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith [Real.exp_le_exp.mpr (heval_le k p)]
  have h0 : Tendsto (fun k : ℕ => residual L (trajectory L η θ₀ k)) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hc_pos : 0 < 1 / (1 + Real.exp M) := by positivity
  have hev := (tendsto_order.mp h0).2 (1 / (1 + Real.exp M)) hc_pos
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  linarith [hN N (le_refl N), hres_ge N]

/-- Lemma 4 (partial-sum form): `∑_{k < N} R(θ_k) → +∞` as `N → ∞`. -/
theorem residual_partial_sums_tendsto_atTop {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ₀ : Params m) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, residual L (trajectory L η θ₀ k)) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => residual_nonneg L _)).mp
    (residual_not_summable hL hη θ₀)

end

end MAIS.O82

