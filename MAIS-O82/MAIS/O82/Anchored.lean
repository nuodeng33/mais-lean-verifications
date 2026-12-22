import MAIS.A8.Monotonicity
import MAIS.O82.Residual

/-!
# MAIS-O82 Step 3: Anchored Positive Neuron Drives Probe Logit to `+∞`

Formalizes Step 3 of `o82-note.pdf` (MAIS-O82 / Issue #26):
if a neuron `j` starts with all four coordinates strictly positive (`a_j > 0` and
`u_{j,i} > 0` for all `i : Fin 3`), it remains strictly active on every training
input forever, harvests at least `η * a_{j,0} * R_k` on the probe preactivation
at every step, and single-handedly drives `evalNet (trajectory L η θ₀ k) (xStar L) → +∞`.
-/

namespace MAIS.O82

open MAIS.A8 Filter Topology

noncomputable section

/-- Neuron `j` is anchored (all four parameters strictly positive). -/
def isAnchored {m : ℕ} (θ : Params m) (j : Fin m) : Prop :=
  0 < θ.1 j ∧ ∀ i : Fin 3, 0 < θ.2 j i

lemma anchored_dot3_xTrain_pos (L : ℕ) {m : ℕ} {θ : Params m} {j : Fin m}
    (ha : isAnchored θ j) (p : Fin L) :
    0 < dot3 (θ.2 j) (xTrain L p.1) := by
  simp only [dot3, xTrain, xAbs, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h0 := ha.2 0
  have h1 := ha.2 1
  have h2 := ha.2 2
  have hp : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma anchored_dot3_xStar_pos (L : ℕ) {m : ℕ} {θ : Params m} {j : Fin m}
    (ha : isAnchored θ j) :
    0 < dot3 (θ.2 j) (xStar L) := by
  simp only [dot3, xStar, xAbs, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_zero, mul_zero, add_zero]
  have h0 := ha.2 0
  have h1 := ha.2 1
  have hp : (0 : ℝ) ≤ (pStar L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma anchored_B_vec_nonneg (L : ℕ) {m : ℕ} {θ : Params m} {j : Fin m}
    (ha : isAnchored θ j) (i : Fin 3) :
    0 ≤ B_vec L θ j i := by
  unfold B_vec
  refine Finset.sum_nonneg fun p _ => ?_
  have hlam : 0 ≤ lambdaWeight L θ p := by unfold lambdaWeight; positivity
  have hpos := anchored_dot3_xTrain_pos L ha p
  have hrd : reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) = 1 := by
    unfold reluDeriv; exact ite_eq_left hpos
  rw [hrd, mul_one]
  exact mul_nonneg hlam (xTrain_coord_nonneg L p i)

/-- Anchoredness is preserved by every gradient step (and `a_j` never decreases). -/
lemma isAnchored_gdStep (L : ℕ) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} {θ : Params m} {j : Fin m}
    (ha : isAnchored θ j) :
    isAnchored (gdStep L η θ) j ∧ θ.1 j ≤ (gdStep L η θ).1 j := by
  have ha_ge : θ.1 j ≤ (gdStep L η θ).1 j := by
    simp only [gdStep, A_coeff]
    have hsum : 0 ≤ ∑ p : Fin L, lambdaWeight L θ p * relu (dot3 (θ.2 j) (xTrain L p.1)) :=
      Finset.sum_nonneg fun p _ =>
        mul_nonneg (by unfold lambdaWeight; positivity) (relu_nonneg _)
    linarith [mul_nonneg hη hsum]
  refine ⟨⟨lt_of_lt_of_le ha.1 ha_ge, fun i => ?_⟩, ha_ge⟩
  simp only [gdStep]
  have h1 : 0 ≤ η * θ.1 j * B_vec L θ j i :=
    mul_nonneg (mul_nonneg hη (le_of_lt ha.1)) (anchored_B_vec_nonneg L ha i)
  linarith [ha.2 i]

/-- Induction along the trajectory: an initially anchored neuron stays anchored forever
with `a_{j,k} ≥ a_{j,0} > 0`. -/
lemma isAnchored_traj (L : ℕ) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} {θ₀ : Params m} {j : Fin m}
    (ha : isAnchored θ₀ j) :
    ∀ k : ℕ, isAnchored (trajectory L η θ₀ k) j ∧ θ₀.1 j ≤ (trajectory L η θ₀ k).1 j
  | 0 => ⟨by simpa [trajectory_zero] using ha, by simp [trajectory_zero]⟩
  | k + 1 => by
    rw [trajectory_succ]
    obtain ⟨hak, hge⟩ := isAnchored_traj L hη ha k
    obtain ⟨ha', hge'⟩ := isAnchored_gdStep L hη hak
    exact ⟨ha', hge.trans hge'⟩

/-- One-step probe preactivation gain for an anchored neuron:
`s_{j,k+1} ≥ s_{j,k} + η * a_{j,k} * R_k`. -/
lemma anchored_probe_preact_step {L : ℕ} {η : ℝ} (hη : 0 ≤ η) {m : ℕ} {θ : Params m} {j : Fin m}
    (ha : isAnchored θ j) :
    dot3 (θ.2 j) (xStar L) + η * θ.1 j * residual L θ ≤
      dot3 ((gdStep L η θ).2 j) (xStar L) := by
  have hdot_step :
      dot3 ((gdStep L η θ).2 j) (xStar L) =
        dot3 (θ.2 j) (xStar L) + η * θ.1 j * dot3 (B_vec L θ j) (xStar L) := by
    unfold dot3 gdStep
    simp only [Fin.sum_univ_three]
    ring
  rw [hdot_step]
  have hB_dot : residual L θ ≤ dot3 (B_vec L θ j) (xStar L) := by
    unfold dot3 B_vec residual
    calc
      ∑ p : Fin L, lambdaWeight L θ p
        ≤ ∑ p : Fin L, lambdaWeight L θ p * dot3 (xTrain L p.1) (xStar L) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hlam : 0 ≤ lambdaWeight L θ p := by unfold lambdaWeight; positivity
          have h1 := dot3_xTrain_xStar_ge_one L p.1
          nlinarith
      _ = ∑ p : Fin L, ∑ i : Fin 3,
            (lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i) * xStar L i := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hrd : reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) = 1 := by
            unfold reluDeriv; exact ite_eq_left (anchored_dot3_xTrain_pos L ha p)
          rw [hrd]
          unfold dot3
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i : Fin 3, ∑ p : Fin L,
            (lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i) * xStar L i :=
          Finset.sum_comm
      _ = ∑ i : Fin 3,
            (∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i) *
              xStar L i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hηa : 0 ≤ η * θ.1 j := mul_nonneg hη (le_of_lt ha.1)
  nlinarith

/-- Telescoping lower bound on the probe preactivation of an anchored neuron:
`s_{j,k} ≥ s_{j,0} + η * a_{j,0} * ∑_{t < k} R(θ_t)`. -/
lemma anchored_probe_preact_traj (L : ℕ) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} {θ₀ : Params m} {j : Fin m}
    (ha : isAnchored θ₀ j) :
    ∀ k : ℕ,
      dot3 (θ₀.2 j) (xStar L) +
        η * θ₀.1 j * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t) ≤
      dot3 ((trajectory L η θ₀ k).2 j) (xStar L)
  | 0 => by simp [trajectory_zero]
  | k + 1 => by
    rw [trajectory_succ, Finset.sum_range_succ, mul_add]
    obtain ⟨hak, hage⟩ := isAnchored_traj L hη ha k
    have hstep := anchored_probe_preact_step (L := L) hη hak
    have hih := anchored_probe_preact_traj L hη ha k
    have hres_nn := residual_nonneg L (trajectory L η θ₀ k)
    have hmul : η * θ₀.1 j * residual L (trajectory L η θ₀ k) ≤
        η * (trajectory L η θ₀ k).1 j * residual L (trajectory L η θ₀ k) := by
      have : η * θ₀.1 j ≤ η * (trajectory L η θ₀ k).1 j := mul_le_mul_of_nonneg_left hage hη
      exact mul_le_mul_of_nonneg_right this hres_nn
    linarith

/-- Step 3 (`o82-note.pdf`): if some neuron `j` is anchored at initialization, then
for every `L ≥ 1` and `η > 0`, the probe logit diverges to `+∞`. -/
theorem anchored_probe_logit_tendsto_atTop {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {θ₀ : Params m} {j : Fin m} (ha : isAnchored θ₀ j) :
    Tendsto (fun k : ℕ => evalNet (trajectory L η θ₀ k) (xStar L)) atTop atTop := by
  have hη0 : 0 ≤ η := le_of_lt hη
  set C_rest : ℝ := ∑ r ∈ Finset.univ.erase j, θ₀.1 r * relu (dot3 (θ₀.2 r) (xStar L))
  have hlower : ∀ k : ℕ,
      θ₀.1 j * (dot3 (θ₀.2 j) (xStar L) +
        η * θ₀.1 j * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) + C_rest ≤
      evalNet (trajectory L η θ₀ k) (xStar L) := by
    intro k
    unfold evalNet
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hother : C_rest ≤
        ∑ r ∈ Finset.univ.erase j,
          (trajectory L η θ₀ k).1 r * relu (dot3 ((trajectory L η θ₀ k).2 r) (xStar L)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hmono : ∀ n : ℕ,
          θ₀.1 r * relu (dot3 (θ₀.2 r) (xStar L)) ≤
            (trajectory L η θ₀ n).1 r * relu (dot3 ((trajectory L η θ₀ n).2 r) (xStar L)) := by
        intro n
        induction n with
        | zero => simp [trajectory_zero]
        | succ n ih =>
          rw [trajectory_succ]
          exact ih.trans (neuron_probe_step_mono hL hη0 (trajectory L η θ₀ n) r)
      exact hmono k
    obtain ⟨hak, hage⟩ := isAnchored_traj L hη0 ha k
    have hs_pos : 0 < dot3 ((trajectory L η θ₀ k).2 j) (xStar L) := anchored_dot3_xStar_pos L hak
    have hs_le := anchored_probe_preact_traj L hη0 ha k
    have hrelu_eq : relu (dot3 ((trajectory L η θ₀ k).2 j) (xStar L)) =
        dot3 ((trajectory L η θ₀ k).2 j) (xStar L) :=
      max_eq_left (le_of_lt hs_pos)
    have hj_term :
        θ₀.1 j * (dot3 (θ₀.2 j) (xStar L) +
          η * θ₀.1 j * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) ≤
        (trajectory L η θ₀ k).1 j * relu (dot3 ((trajectory L η θ₀ k).2 j) (xStar L)) := by
      rw [hrelu_eq]
      calc
        θ₀.1 j * (dot3 (θ₀.2 j) (xStar L) +
            η * θ₀.1 j * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t))
          ≤ θ₀.1 j * dot3 ((trajectory L η θ₀ k).2 j) (xStar L) :=
            mul_le_mul_of_nonneg_left hs_le (le_of_lt ha.1)
        _ ≤ (trajectory L η θ₀ k).1 j * dot3 ((trajectory L η θ₀ k).2 j) (xStar L) :=
            mul_le_mul_of_nonneg_right hage (le_of_lt hs_pos)
    linarith
  have hdiv : Tendsto (fun k : ℕ => ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) atTop atTop :=
    residual_partial_sums_tendsto_atTop hL hη0 θ₀
  have hlin : Tendsto (fun k : ℕ =>
      θ₀.1 j * (dot3 (θ₀.2 j) (xStar L) +
        η * θ₀.1 j * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) + C_rest) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ =>
        (η * θ₀.1 j) * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) atTop atTop :=
      hdiv.const_mul_atTop (mul_pos hη ha.1)
    have h2 : Tendsto (fun k : ℕ =>
        dot3 (θ₀.2 j) (xStar L) +
          (η * θ₀.1 j) * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t)) atTop atTop :=
      tendsto_atTop_add_const_left atTop _ h1
    have h3 : Tendsto (fun k : ℕ =>
        θ₀.1 j * (dot3 (θ₀.2 j) (xStar L) +
          (η * θ₀.1 j) * ∑ t ∈ Finset.range k, residual L (trajectory L η θ₀ t))) atTop atTop :=
      h2.const_mul_atTop ha.1
    exact tendsto_atTop_add_const_right atTop _ h3
  exact tendsto_atTop_mono hlower hlin

/-- Corollary of Step 3: every trajectory with an anchored neuron eventually has strictly
positive probe logit. -/
theorem anchored_eventually_pos {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {θ₀ : Params m} {j : Fin m} (ha : isAnchored θ₀ j) :
    ∃ k : ℕ, 0 < evalNet (trajectory L η θ₀ k) (xStar L) := by
  have h := (tendsto_atTop.mp (anchored_probe_logit_tendsto_atTop hL hη ha)) 1
  rcases Filter.eventually_atTop.mp h with ⟨k, hk⟩
  exact ⟨k, by linarith [hk k (le_refl k)]⟩

end

end MAIS.O82

