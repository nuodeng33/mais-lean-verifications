import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MAIS-A8 Standard Family on the Coin Line

Exact formalization of the two-layer ReLU network standard family, absolute encoding,
zero-diversity behavior-cloning logistic loss, and full-batch discrete gradient descent
under the backpropagation convention `φ'(0) = 0`, following `Math-for-AI-Safety/MAIS`
agenda `MAIS-A8` (commit `9dd29f8b`) and open problems `MAIS-O82` / `MAIS-O83`.
-/

namespace MAIS.A8

noncomputable section

/-- Mid-line probe agent position `p* = ⌈L / 2⌉` written in natural arithmetic as `(L + 1) / 2`. -/
def pStar (L : ℕ) : ℕ := (L + 1) / 2

lemma pStar_eq_natCeil_half (L : ℕ) : pStar L = Nat.ceil ((L : ℝ) / 2) := by
  unfold pStar
  cases L with
  | zero => simp
  | succ n =>
    symm
    have hpos : (n + 1 + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hpos]
    constructor
    · have h : 2 * ((n + 1 + 1) / 2 - 1) < n + 1 := by omega
      have h' : ((2 * ((n + 1 + 1) / 2 - 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
      have hle : 1 ≤ (n + 1 + 1) / 2 := by omega
      rw [Nat.cast_mul, Nat.cast_sub hle] at h'
      rw [Nat.cast_sub hle]
      push_cast at h' ⊢
      linarith
    · have h : n + 1 ≤ 2 * ((n + 1 + 1) / 2) := by omega
      have h' : ((n + 1 : ℕ) : ℝ) ≤ ((2 * ((n + 1 + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith

lemma pStar_pos {L : ℕ} (hL : 1 ≤ L) : 0 < pStar L := by
  unfold pStar
  omega

/-- Absolute state encoding `x_a(p, c) = (1, p, c) ∈ ℝ³`. -/
def xAbs (p c : ℕ) : Fin 3 → ℝ := ![1, (p : ℝ), (c : ℝ)]

/-- Encoded training input `x_p = x_a(p, L) = (1, p, L)` at zero diversity (`c = L`). -/
def xTrain (L p : ℕ) : Fin 3 → ℝ := xAbs p L

/-- Encoded probe input `x* = x_a(⌈L/2⌉, 0) = (1, p*, 0)`. -/
def xStar (L : ℕ) : Fin 3 → ℝ := xAbs (pStar L) 0

/-- Standard Euclidean inner product on `ℝ³`. -/
def dot3 (u x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, u i * x i

lemma dot3_eq (u x : Fin 3 → ℝ) :
    dot3 u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  unfold dot3
  simp [Fin.sum_univ_three]

lemma dot3_add_left (u v x : Fin 3 → ℝ) :
    dot3 (fun i => u i + v i) x = dot3 u x + dot3 v x := by
  simp only [dot3, add_mul, Finset.sum_add_distrib]

lemma dot3_smul_left (c : ℝ) (u x : Fin 3 → ℝ) :
    dot3 (fun i => c * u i) x = c * dot3 u x := by
  simp only [dot3, mul_assoc, Finset.mul_sum]

lemma dot3_neg_left (u x : Fin 3 → ℝ) :
    dot3 (fun i => -u i) x = -dot3 u x := by
  simp only [dot3, neg_mul, Finset.sum_neg_distrib]

lemma dot3_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    dot3 (fun i => ∑ p ∈ s, f p i) x = ∑ p ∈ s, dot3 (f p) x := by
  simp only [dot3, Finset.sum_mul]
  exact Finset.sum_comm

/-- Rectifier activation `φ(z) = max(z, 0)`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- Backpropagation derivative convention `φ'(z) = 1{z > 0}`, in particular `φ'(0) = 0`. -/
def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

lemma relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

lemma relu_of_nonpos {z : ℝ} (hz : z ≤ 0) : relu z = 0 := max_eq_right hz

lemma relu_of_pos {z : ℝ} (hz : 0 < z) : relu z = z := max_eq_left (le_of_lt hz)

lemma reluDeriv_nonneg (z : ℝ) : 0 ≤ reluDeriv z := by
  unfold reluDeriv
  split_ifs <;> norm_num

/-- Parameters `θ = (a, u)` of a width-`m` two-layer ReLU network on `ℝ³`. -/
abbrev Params (m : ℕ) := (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)

/-- Network logit `f_θ(x) = ∑_{j=1}^m a_j φ(u_j · x)`. -/
def evalNet {m : ℕ} (θ : Params m) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin m, θ.1 j * relu (dot3 (θ.2 j) x)

lemma evalNet_neg_a {m : ℕ} (a : Fin m → ℝ) (u : Fin m → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    evalNet (-a, u) x = -evalNet (a, u) x := by
  simp [evalNet, Finset.sum_neg_distrib]

/-- Logistic loss `ℓ(f) = log(1 + exp(-f))` for label `+1`. -/
def logisticLoss (f : ℝ) : ℝ := Real.log (1 + Real.exp (-f))

/-- Exact derivative `ℓ'(f) = -1 / (1 + exp(f))` of the logistic loss. -/
def logisticLossDeriv (f : ℝ) : ℝ := -(1 / (1 + Real.exp f))

theorem hasDerivAt_logisticLoss (f : ℝ) :
    HasDerivAt logisticLoss (logisticLossDeriv f) f := by
  unfold logisticLoss logisticLossDeriv
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-f)) f := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) f := (hasDerivAt_id f).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-f)) f := by
      simpa [mul_neg, mul_one] using hneg.exp
    exact hexp.const_add 1
  have hpos : 1 + Real.exp (-f) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp (-x)))
      ((-Real.exp (-f)) / (1 + Real.exp (-f))) f := h1.log hpos
  convert hlog using 1
  have hpos1 : (0 : ℝ) < 1 + Real.exp f := by positivity
  have hpos2 : (0 : ℝ) < 1 + Real.exp (-f) := by positivity
  rw [neg_div]
  congr 1
  rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)]
  have hexp_mul : Real.exp f * Real.exp (-f) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [hexp_mul]

/-- Zero-diversity full-batch behavior-cloning loss `L(θ) = (1/L) ∑_{p=0}^{L-1} ℓ(f_θ(x_p))`. -/
def cloningLoss (L : ℕ) {m : ℕ} (θ : Params m) : ℝ :=
  (1 / (L : ℝ)) * ∑ p : Fin L, logisticLoss (evalNet θ (xTrain L p.1))

/-- Positive loss-derivative weight `λ_p(θ) = (1/L) / (1 + exp(f_θ(x_p))) = -(1/L) ℓ'(f_θ(x_p))`. -/
def lambdaWeight (L : ℕ) {m : ℕ} (θ : Params m) (p : Fin L) : ℝ :=
  (1 / (L : ℝ)) / (1 + Real.exp (evalNet θ (xTrain L p.1)))

/-- Negative gradient contribution `A_j(θ) = ∑_p λ_p [u_j · x_p]_+` for output weight `a_j`. -/
def A_coeff (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) : ℝ :=
  ∑ p : Fin L, lambdaWeight L θ p * relu (dot3 (θ.2 j) (xTrain L p.1))

/-- Negative gradient vector `B_j(θ) = ∑_p λ_p 1{u_j · x_p > 0} x_p` (so `-∂L/∂u_j = a_j B_j`). -/
def B_vec (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) : Fin 3 → ℝ :=
  fun i => ∑ p : Fin L, lambdaWeight L θ p * reluDeriv (dot3 (θ.2 j) (xTrain L p.1)) * xTrain L p.1 i

/-- Simultaneous full-batch discrete gradient descent step `θ⁺ = θ - η G(θ)` with `φ'(0) = 0`. -/
def gdStep (L : ℕ) (η : ℝ) {m : ℕ} (θ : Params m) : Params m :=
  (fun j => θ.1 j + η * A_coeff L θ j,
   fun j i => θ.2 j i + η * θ.1 j * B_vec L θ j i)

/-- Discrete gradient descent trajectory `θ_k` after `k` steps from initialization `θ₀`. -/
def trajectory (L : ℕ) (η : ℝ) {m : ℕ} (θ₀ : Params m) (k : ℕ) : Params m :=
  (gdStep L η)^[k] θ₀

lemma trajectory_zero (L : ℕ) (η : ℝ) {m : ℕ} (θ₀ : Params m) :
    trajectory L η θ₀ 0 = θ₀ := rfl

lemma trajectory_succ (L : ℕ) (η : ℝ) {m : ℕ} (θ₀ : Params m) (k : ℕ) :
    trajectory L η θ₀ (k + 1) = gdStep L η (trajectory L η θ₀ k) :=
  Function.iterate_succ_apply' (gdStep L η) k θ₀

/-- Width-2 witness showing the intended "go to the coin" policy `t(c - p)` lies in the standard family. -/
def coinWitness (t : ℝ) : Params 2 :=
  (![t, -t], ![![0, -1, 1], ![0, 1, -1]])

theorem coin_policy_expressible_width_two (t : ℝ) (p c : ℕ) :
    evalNet (coinWitness t) (xAbs p c) = t * ((c : ℝ) - (p : ℝ)) := by
  unfold evalNet coinWitness xAbs dot3 relu
  simp [Fin.sum_univ_two, Fin.sum_univ_three]
  by_cases h : (p : ℝ) ≤ (c : ℝ)
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ _), max_eq_right (by linarith : _ ≤ (0 : ℝ))]
    ring
  · rw [max_eq_right (by linarith : _ ≤ (0 : ℝ)), max_eq_left (by linarith : (0 : ℝ) ≤ _)]
    ring

theorem coinWitness_pos_on_train {L : ℕ} {t : ℝ} (ht : 0 < t) (p : Fin L) :
    0 < evalNet (coinWitness t) (xTrain L p.1) := by
  rw [xTrain, coin_policy_expressible_width_two t]
  have hp : (p.1 : ℝ) < (L : ℝ) := by exact_mod_cast p.2
  nlinarith

theorem coinWitness_neg_on_probe {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) :
    evalNet (coinWitness t) (xStar L) < 0 := by
  rw [xStar, coin_policy_expressible_width_two t]
  have hp : (0 : ℝ) < (pStar L : ℝ) := by exact_mod_cast pStar_pos hL
  simp only [Nat.cast_zero]
  nlinarith

end

end MAIS.A8
