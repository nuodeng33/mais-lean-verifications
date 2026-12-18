import O53Foundations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

open scoped BigOperators
namespace MAIS.O53

noncomputable def classWeight {G : Type*} [Fintype G] (z : G → ℝ) (c : G) : ℝ :=
  Real.exp (z c) / (∑ d, Real.exp (z d))

theorem classWeight_nonneg {G : Type*} [Fintype G] (z : G → ℝ) (c : G) :
    0 ≤ classWeight z c := by unfold classWeight; positivity

theorem classWeight_wrong_sum {G : Type*} [Fintype G] [DecidableEq G]
    (z : G → ℝ) (c : G) :
    (∑ d ∈ Finset.univ.erase c, classWeight z d) = 1 - classWeight z c := by
  have hD : 0 < ∑ d, Real.exp (z d) :=
    Finset.sum_pos' (fun d _ => (Real.exp_pos _).le) ⟨c, Finset.mem_univ _, Real.exp_pos _⟩
  have hsum : (∑ d, classWeight z d) = 1 := by
    simp only [classWeight, ← Finset.sum_div, div_self hD.ne']
  have h := Finset.sum_erase_add Finset.univ (classWeight z) (Finset.mem_univ c)
  linarith

theorem negative_log_softmax_deriv {G : Type*} [Fintype G] [DecidableEq G]
    (z : G → ℝ → ℝ) (v : G → ℝ) (t : ℝ) (c : G)
    (hz : ∀ d, HasDerivAt (z d) (v d) t) :
    HasDerivAt (fun x => -Real.log (classWeight (fun d => z d x) c))
      (-(∑ d ∈ Finset.univ.erase c, classWeight (fun j => z j t) d * (v c - v d))) t := by
  let Z := fun x => ∑ d, Real.exp (z d x)
  have Zpos (x : ℝ) : 0 < Z x :=
    Finset.sum_pos' (fun d _ => (Real.exp_pos _).le)
      ⟨c, Finset.mem_univ _, Real.exp_pos _⟩
  have hZ : HasDerivAt Z (∑ d, Real.exp (z d t) * v d) t := by
    exact HasDerivAt.fun_sum (fun d _ => (hz d).exp)
  have hdiff := (hZ.log (Zpos t).ne').sub (hz c)
  have H : (fun x => -Real.log (classWeight (fun d => z d x) c)) =
      (fun x => Real.log (Z x) - z c x) := by
    funext x
    unfold classWeight
    rw [Real.log_div (Real.exp_pos _).ne' (Zpos x).ne', Real.log_exp]
    ring
  rw [H]
  convert hdiff using 1
  have hv : (∑ d, Real.exp (z d t) * v d) / Z t =
      ∑ d, classWeight (fun j => z j t) d * v d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    simp only [classWeight,Z]
    ring
  rw [hv]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, classWeight_wrong_sum,
    ← Finset.sum_erase_add Finset.univ (fun d => classWeight (fun j => z j t) d * v d) (Finset.mem_univ c)]
  ring

/-- Full-table average of the probabilities assigned to incorrect classes. -/
noncomputable def fullResidual {G : Type*} [Fintype G] [Mul G]
    {m : ℕ} (θ : Fin m → Neuron G) : ℝ :=
  (∑ a : G, ∑ b : G, (1 - scoreProb θ a b (a*b))) / (Fintype.card G : ℝ)^2

theorem fullResidual_wrong_sum {G : Type*} [Fintype G] [Mul G] [DecidableEq G]
    {m : ℕ} (θ : Fin m → Neuron G) :
    (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), scoreProb θ a b c)
      / (Fintype.card G : ℝ)^2 = fullResidual θ := by
  have h (a b : G) : (∑ c ∈ Finset.univ.erase (a*b), scoreProb θ a b c) =
      1 - scoreProb θ a b (a*b) := classWeight_wrong_sum (logit θ a b) (a*b)
  simp only [h, fullResidual]

/-- Original unscaled logits and exact full-table mean negative log likelihood.
A direction whose logit derivatives are v has this loss derivative. -/
theorem full_loss_deriv_of_logit_deriv {G : Type*} [Fintype G] [Mul G] [DecidableEq G]
    {m : ℕ} (θ : ℝ → Fin m → Neuron G) (t : ℝ) (v : G → G → G → ℝ)
    (hv : ∀ a b c, HasDerivAt (fun x => logit (θ x) a b c) (v a b c) t) :
    HasDerivAt (fun x => loss (θ x))
      (-(∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
        scoreProb (θ t) a b c * (v a b (a*b) - v a b c)) / (Fintype.card G : ℝ)^2) t := by
  have h (a b : G) := negative_log_softmax_deriv
    (fun c x => logit (θ x) a b c) (v a b) t (a*b) (hv a b)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => h a b))
  have hdiv := hd.div_const ((Fintype.card G : ℝ)^2)
  simpa only [← Finset.sum_neg_distrib, loss, classWeight, scoreProb] using hdiv

#print axioms fullResidual_wrong_sum
#print axioms full_loss_deriv_of_logit_deriv
#print axioms classWeight_wrong_sum
#print axioms negative_log_softmax_deriv
end MAIS.O53
