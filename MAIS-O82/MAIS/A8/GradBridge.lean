import MAIS.A8.StandardFamily

/-!
# Exact Gradient Bridge for MAIS-A8 Cloning Loss

Proves formally that the negative partial derivatives of `cloningLoss L θ`
with respect to every output weight `a_j` (everywhere) and every hidden weight
coordinate `u_{j,i}` (whenever `u_j · x_p ≠ 0` for all training points `p`)
equal `A_coeff L θ j` and `a_j * B_vec L θ j i` respectively, and that `gdStep`
equals exact simultaneous coordinate gradient descent `θ - η ∇ cloningLoss L θ`
on the differentiable locus.
-/

namespace MAIS.A8

noncomputable section

/-- `lambdaWeight` is literally `-(1/L)` times the derivative of `logisticLoss`. -/
lemma lambdaWeight_eq_neg_div_L_mul_deriv (L : ℕ) {m : ℕ} (θ : Params m) (p : Fin L) :
    lambdaWeight L θ p =
      -(1 / (L : ℝ)) * logisticLossDeriv (evalNet θ (xTrain L p.1)) := by
  unfold lambdaWeight logisticLossDeriv
  ring

/-- Derivative of an affine map `t ↦ t * c + d` at `x` is `c`. -/
private lemma hasDerivAt_affine_mul_add (c d x : ℝ) :
    HasDerivAt (fun t : ℝ => t * c + d) c x := by
  have h := ((hasDerivAt_id' x).mul_const c).add_const d
  simpa only [one_mul] using h

/-- Exact partial derivative of `cloningLoss L` w.r.t. output weight `a_j` (holds everywhere). -/
theorem hasDerivAt_cloningLoss_a (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) :
    HasDerivAt
      (fun t : ℝ => cloningLoss L (Function.update θ.1 j t, θ.2))
      (-A_coeff L θ j) (θ.1 j) := by
  unfold cloningLoss
  have hterm : ∀ p : Fin L,
      HasDerivAt
        (fun t : ℝ => logisticLoss (evalNet (Function.update θ.1 j t, θ.2) (xTrain L p.1)))
        (logisticLossDeriv (evalNet θ (xTrain L p.1)) * relu (dot3 (θ.2 j) (xTrain L p.1)))
        (θ.1 j) := by
    intro p
    have heval : HasDerivAt
        (fun t : ℝ => evalNet (Function.update θ.1 j t, θ.2) (xTrain L p.1))
        (relu (dot3 (θ.2 j) (xTrain L p.1))) (θ.1 j) := by
      unfold evalNet
      have hsum : (fun t : ℝ => ∑ k : Fin m, Function.update θ.1 j t k * relu (dot3 (θ.2 k) (xTrain L p.1))) =
          (fun t : ℝ => t * relu (dot3 (θ.2 j) (xTrain L p.1)) +
            ∑ k ∈ Finset.univ.erase j, θ.1 k * relu (dot3 (θ.2 k) (xTrain L p.1))) := by
        ext t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [hsum]
      exact hasDerivAt_affine_mul_add _ _ _
    have h_at : evalNet (Function.update θ.1 j (θ.1 j), θ.2) (xTrain L p.1) =
        evalNet θ (xTrain L p.1) := by
      rw [Function.update_eq_self]
    have hlog : HasDerivAt logisticLoss
        (logisticLossDeriv (evalNet θ (xTrain L p.1)))
        (evalNet (Function.update θ.1 j (θ.1 j), θ.2) (xTrain L p.1)) := by
      rw [h_at]
      exact hasDerivAt_logisticLoss (evalNet θ (xTrain L p.1))
    have hcomp : HasDerivAt
        (logisticLoss ∘ fun t : ℝ => evalNet (Function.update θ.1 j t, θ.2) (xTrain L p.1))
        (logisticLossDeriv (evalNet θ (xTrain L p.1)) * relu (dot3 (θ.2 j) (xTrain L p.1)))
        (θ.1 j) :=
      HasDerivAt.comp (θ.1 j) hlog heval
    exact hcomp
  have hsum_all := HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hterm p
  have hmul := hsum_all.const_mul (1 / (L : ℝ))
  have hderiv_eq :
      (1 / (L : ℝ)) *
        ∑ p : Fin L, logisticLossDeriv (evalNet θ (xTrain L p.1)) * relu (dot3 (θ.2 j) (xTrain L p.1)) =
      -A_coeff L θ j := by
    unfold A_coeff lambdaWeight logisticLossDeriv
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [← hderiv_eq]
  exact hmul

/-- Derivative of `relu` at any nonzero point `z ≠ 0` equals `reluDeriv z`. -/
lemma hasDerivAt_relu_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt relu (reluDeriv z) z := by
  unfold relu reluDeriv
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hite : (if 0 < z then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h => absurd h (not_lt_of_gt hlt)
    rw [hite]
    have hev : (fun x : ℝ => max x 0) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      exact max_eq_right (le_of_lt hx)
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  · have hite : (if 0 < z then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h => absurd hgt h
    rw [hite]
    have hev : (fun x : ℝ => max x 0) =ᶠ[nhds z] id := by
      filter_upwards [lt_mem_nhds hgt] with x hx
      exact max_eq_left (le_of_lt hx)
    exact (hasDerivAt_id z).congr_of_eventuallyEq hev

/-- Exact partial derivative of `cloningLoss L` w.r.t. hidden weight coordinate `u_{j,i}`
on the differentiable locus where `u_j · x_p ≠ 0` for all training inputs `p`. -/
theorem hasDerivAt_cloningLoss_u (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) (i : Fin 3)
    (hnd : ∀ p : Fin L, dot3 (θ.2 j) (xTrain L p.1) ≠ 0) :
    HasDerivAt
      (fun t : ℝ => cloningLoss L (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i t)))
      (-(θ.1 j * B_vec L θ j i)) (θ.2 j i) := by
  unfold cloningLoss
  have hterm : ∀ p : Fin L,
      HasDerivAt
        (fun t : ℝ => logisticLoss (evalNet (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i t)) (xTrain L p.1)))
        (logisticLossDeriv (evalNet θ (xTrain L p.1)) *
          (θ.1 j * (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i)))
        (θ.2 j i) := by
    intro p
    have hdot : HasDerivAt
        (fun t : ℝ => dot3 (Function.update (θ.2 j) i t) (xTrain L p.1))
        (xTrain L p.1 i) (θ.2 j i) := by
      unfold dot3
      have hsplit : (fun t : ℝ => ∑ r : Fin 3, Function.update (θ.2 j) i t r * xTrain L p.1 r) =
          (fun t : ℝ => t * xTrain L p.1 i +
            ∑ r ∈ Finset.univ.erase i, θ.2 j r * xTrain L p.1 r) := by
        ext t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
      rw [hsplit]
      exact hasDerivAt_affine_mul_add _ _ _
    have hdot_at : dot3 (Function.update (θ.2 j) i (θ.2 j i)) (xTrain L p.1) =
        dot3 (θ.2 j) (xTrain L p.1) := by
      rw [Function.update_eq_self]
    have hrelu_pt : HasDerivAt relu
        (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)))
        (dot3 (Function.update (θ.2 j) i (θ.2 j i)) (xTrain L p.1)) := by
      rw [hdot_at]
      exact hasDerivAt_relu_of_ne_zero (hnd p)
    have hrelu : HasDerivAt
        (relu ∘ fun t : ℝ => dot3 (Function.update (θ.2 j) i t) (xTrain L p.1))
        (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i) (θ.2 j i) :=
      HasDerivAt.comp (θ.2 j i) hrelu_pt hdot
    have heval : HasDerivAt
        (fun t : ℝ => evalNet (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i t)) (xTrain L p.1))
        (θ.1 j * (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i)) (θ.2 j i) := by
      unfold evalNet
      have hsplit : (fun t : ℝ => ∑ k : Fin m, θ.1 k * relu (dot3 (Function.update θ.2 j (Function.update (θ.2 j) i t) k) (xTrain L p.1))) =
          (fun t : ℝ => θ.1 j * relu (dot3 (Function.update (θ.2 j) i t) (xTrain L p.1)) +
            ∑ k ∈ Finset.univ.erase j, θ.1 k * relu (dot3 (θ.2 k) (xTrain L p.1))) := by
        ext t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [hsplit]
      exact (hrelu.const_mul (θ.1 j)).add_const
        (∑ k ∈ Finset.univ.erase j, θ.1 k * relu (dot3 (θ.2 k) (xTrain L p.1)))
    have heval_at : evalNet (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i (θ.2 j i))) (xTrain L p.1) =
        evalNet θ (xTrain L p.1) := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hlog : HasDerivAt logisticLoss
        (logisticLossDeriv (evalNet θ (xTrain L p.1)))
        (evalNet (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i (θ.2 j i))) (xTrain L p.1)) := by
      rw [heval_at]
      exact hasDerivAt_logisticLoss (evalNet θ (xTrain L p.1))
    have hcomp : HasDerivAt
        (logisticLoss ∘ fun t : ℝ => evalNet (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i t)) (xTrain L p.1))
        (logisticLossDeriv (evalNet θ (xTrain L p.1)) *
          (θ.1 j * (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i)))
        (θ.2 j i) :=
      HasDerivAt.comp (θ.2 j i) hlog heval
    exact hcomp
  have hsum_all := HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hterm p
  have hmul := hsum_all.const_mul (1 / (L : ℝ))
  have hderiv_eq :
      (1 / (L : ℝ)) *
        ∑ p : Fin L, logisticLossDeriv (evalNet θ (xTrain L p.1)) *
          (θ.1 j * (reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i)) =
      -(θ.1 j * B_vec L θ j i) := by
    unfold B_vec lambdaWeight logisticLossDeriv
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [← hderiv_eq]
  exact hmul

/-- On the differentiable locus `∀ j p, u_j · x_p ≠ 0`, `gdStep L η θ` equals exact
simultaneous coordinate gradient descent `θ - η ∇ cloningLoss L θ`. -/
theorem gdStep_eq_exact_gd_on_diff_locus (L : ℕ) (η : ℝ) {m : ℕ} (θ : Params m)
    (hnd : ∀ (j : Fin m) (p : Fin L), dot3 (θ.2 j) (xTrain L p.1) ≠ 0) :
    (∀ j : Fin m,
      (gdStep L η θ).1 j =
        θ.1 j - η * deriv (fun t : ℝ => cloningLoss L (Function.update θ.1 j t, θ.2)) (θ.1 j)) ∧
    (∀ (j : Fin m) (i : Fin 3),
      (gdStep L η θ).2 j i =
        θ.2 j i - η * deriv (fun t : ℝ =>
          cloningLoss L (θ.1, Function.update θ.2 j (Function.update (θ.2 j) i t))) (θ.2 j i)) := by
  constructor
  · intro j
    rw [(hasDerivAt_cloningLoss_a L θ j).deriv]
    unfold gdStep
    ring
  · intro j i
    rw [(hasDerivAt_cloningLoss_u L θ j i (hnd j)).deriv]
    unfold gdStep
    ring

end

end MAIS.A8
