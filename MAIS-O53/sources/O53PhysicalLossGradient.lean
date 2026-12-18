import O53PhysicalLossDirection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

def physicalLossAtNeuron (θ : Fin m → Neuron G) (i : Fin m) (z : JointPhysicalRaw G) :=
  loss (Function.update θ i (neuronOfPacked z))

theorem differentiable_physical_loss (θ : Fin m → Neuron G) (i : Fin m)
    (z : JointPhysicalRaw G) : DifferentiableAt ℝ (physicalLossAtNeuron θ i) z := by
  have coord (k : Fin 3 × G) : DifferentiableAt ℝ (fun v : JointPhysicalRaw G => v k) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (β := fun _ : Fin 3 × G => ℝ) k).differentiableAt
  have logitDiff (a b c : G) : DifferentiableAt ℝ
      (fun v : JointPhysicalRaw G => logit (Function.update θ i (neuronOfPacked v)) a b c) z := by
    apply DifferentiableAt.fun_sum
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,margin,neuronOfPacked]
      exact (((coord (0,a)).add (coord (1,b))).pow 2).mul (coord (2,c))
    · simpa [Function.update_of_ne hj] using
        (differentiableAt_const (c := margin ((θ j).u a + (θ j).v b) ((θ j).w c)) (x := z))
  have prob (a b : G) : DifferentiableAt ℝ (fun v : JointPhysicalRaw G =>
      scoreProb (Function.update θ i (neuronOfPacked v)) a b (a*b)) z := by
    unfold scoreProb
    have den : DifferentiableAt ℝ (fun v : JointPhysicalRaw G =>
          ∑ d, Real.exp (logit (Function.update θ i (neuronOfPacked v)) a b d)) z :=
      DifferentiableAt.fun_sum (fun c _ => (logitDiff a b c).exp)
    simp only [div_eq_mul_inv]
    exact (logitDiff a b (a*b)).exp.mul (den.inv (Finset.sum_pos'
      (fun c _ => (Real.exp_pos _).le) ⟨a*b,Finset.mem_univ _,Real.exp_pos _⟩).ne')
  have hl (a b : G) : DifferentiableAt ℝ (fun v : JointPhysicalRaw G =>
    Real.log (scoreProb (Function.update θ i (neuronOfPacked v)) a b (a*b))) z := by
    apply (prob a b).log
    unfold scoreProb
    exact (div_pos (Real.exp_pos _) (Finset.sum_pos' (fun c _ => (Real.exp_pos _).le)
      ⟨a*b,Finset.mem_univ _,Real.exp_pos _⟩)).ne'
  have hs : DifferentiableAt ℝ (fun v : JointPhysicalRaw G =>
    ∑ a : G, ∑ b : G, Real.log (scoreProb (Function.update θ i (neuronOfPacked v)) a b (a*b))) z :=
    DifferentiableAt.fun_sum (fun a _ => DifferentiableAt.fun_sum (fun b _ => hl a b))
  unfold physicalLossAtNeuron loss
  simp only [div_eq_mul_inv]
  exact hs.neg.mul (differentiableAt_const (c := ((Fintype.card G : ℝ)^2)⁻¹))

/-- Negative gradient for the original loss in the physical single-neuron block. -/
theorem physical_loss_has_actual_gradient (θ : Fin m → Neuron G) (i : Fin m) :
    let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
    HasFDerivAt (physicalLossAtNeuron θ i) (-(innerSL ℝ (packedResidualVector θ z))) z := by
  let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
  have hd := (differentiable_physical_loss θ i z).hasFDerivAt
  have eq : fderiv ℝ (physicalLossAtNeuron θ i) z = -(innerSL ℝ (packedResidualVector θ z)) := by
    ext v
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
    have hc := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hd hline (by simp)
    have ho := physical_loss_deriv θ i v
    change HasDerivAt (fun t => physicalLossAtNeuron θ i (z + t • v))
      (- @inner ℝ _ _ (packedResidualVector θ z) v) 0 at ho
    simpa [innerSL_apply_apply] using hc.unique ho
  simpa only [eq] using hd

#print axioms differentiable_physical_loss
#print axioms physical_loss_has_actual_gradient
end
end MAIS.O53
