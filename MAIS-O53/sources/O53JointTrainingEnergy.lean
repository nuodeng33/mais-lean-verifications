import O53OriginalTailSlice
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped BigOperators
open Set MeasureTheory
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

def originalVelocity (θ : Fin m → Neuron G) (i : Fin m) : JointPhysicalRaw G :=
  packedResidualVector θ (packedNeuron θ i)

def originalNormSq (θ : Fin m → Neuron G) : ℝ := ∑ i, ‖packedNeuron θ i‖^2
def originalSpeedSq (θ : Fin m → Neuron G) : ℝ := ∑ i, ‖originalVelocity θ i‖^2

theorem original_energy_along_flow (θ : ℝ → Fin m → Neuron G) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t) :
    HasDerivAt (fun s => originalNormSq (θ s)) (6*exactSignedMarginMass (θ t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i).norm_sq)
  have y := actual_radial_velocity (θ t)
  have id : (∑ i, 2 * @inner ℝ _ _ (packedNeuron (θ t) i) (originalVelocity (θ t) i)) =
      6*exactSignedMarginMass (θ t) := by
    have comm (i : Fin m) : @inner ℝ _ _ (packedNeuron (θ t) i) (originalVelocity (θ t) i) =
        @inner ℝ _ _ (originalVelocity (θ t) i) (packedNeuron (θ t) i) := real_inner_comm _ _
    have E : (∑ i, @inner ℝ _ _ (packedNeuron (θ t) i) (originalVelocity (θ t) i)) =
        ∑ i, @inner ℝ _ _ (originalVelocity (θ t) i) (packedNeuron (θ t) i) :=
      Finset.sum_congr rfl (fun i _ => comm i)
    rw [← Finset.mul_sum,E]
    simp only [originalVelocity]
    rw [y]
    simp only [exactSignedMarginMass,div_eq_mul_inv,smul_eq_mul]
    ring
  rw [← id]
  exact h

private def jointLogitDerivative (θ : Fin m → Neuron G) (a b c : G) : ℝ :=
  ∑ i, packedLogitDirection θ i (originalVelocity θ i) a b c

theorem original_flow_logit_deriv (θ : ℝ → Fin m → Neuron G) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t)
    (a b c : G) :
    HasDerivAt (fun s => logit (θ s) a b c) (jointLogitDerivative (θ t) a b c) t := by
  have coord (i : Fin m) (j : Fin 3 × G) :
      HasDerivAt (fun s => (packedNeuron (θ s) i) j) ((originalVelocity (θ t) i) j) t :=
    ((PiLp.proj (𝕜:=ℝ) 2 (β:=fun _ : Fin 3 × G => ℝ) j).hasFDerivAt.comp_hasDerivAt t (hf i))
  have w (i : Fin m) :
      HasDerivAt (fun s => margin ((θ s i).u a + (θ s i).v b) ((θ s i).w c))
      (packedLogitDirection (θ t) i (originalVelocity (θ t) i) a b c) t := by
    have dz := ((coord i (0,a)).add (coord i (1,b))).pow 2
    have dh := dz.mul (coord i (2,c))
    convert dh using 1
    · funext s
      simp [margin,packedNeuron,embedRawTriple,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    · simp [packedLogitDirection,packedX,packedNeuron,embedRawTriple,Pi.pow_apply,Pi.add_apply]
  exact HasDerivAt.fun_sum (fun i _ => w i)

theorem original_loss_dissipation (θ : ℝ → Fin m → Neuron G) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t) :
    HasDerivAt (fun s => loss (θ s)) (-originalSpeedSq (θ t)) t := by
  have H := full_loss_deriv_of_logit_deriv θ t _
    (original_flow_logit_deriv θ t hf)
  have term (i : Fin m) (a b c : G) :
      packedLogitDirection (θ t) i (originalVelocity (θ t) i) a b (a*b) -
      packedLogitDirection (θ t) i (originalVelocity (θ t) i) a b c =
      @inner ℝ _ _ (packedMarginGradient (packedNeuron (θ t) i) a b c) (originalVelocity (θ t) i) := by
    rw [packed_margin_gradient_pairing]
    unfold packedLogitDirection packedNeuron packedY
    ring
  convert H using 1
  rw [neg_div]
  apply congrArg Neg.neg
  unfold originalSpeedSq
  simp_rw [← real_inner_self_eq_norm_sq, jointLogitDerivative, ← Finset.sum_sub_distrib, term, Finset.mul_sum]
  let T := θ t
  have sums :
      (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), ∑ i,
        scoreProb T a b c * @inner ℝ _ _ (packedMarginGradient (packedNeuron T i) a b c)
          (originalVelocity T i)) =
      ∑ i, ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
        scoreProb T a b c * @inner ℝ _ _ (packedMarginGradient (packedNeuron T i) a b c)
          (originalVelocity T i) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  rw [sums]
  have pair (i : Fin m) : @inner ℝ _ _ (originalVelocity (θ t) i) (originalVelocity (θ t) i) =
      ((Fintype.card G : ℝ)^2)⁻¹ *
        (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
          scoreProb (θ t) a b c * @inner ℝ _ _ (packedMarginGradient (packedNeuron (θ t) i) a b c)
            (originalVelocity (θ t) i)) := by
    change @inner ℝ _ _ (((Fintype.card G : ℝ)^2)⁻¹ •
      (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
        scoreProb (θ t) a b c • packedMarginGradient (packedNeuron (θ t) i) a b c))
      (originalVelocity (θ t) i) = _
    simp only [real_inner_smul_left,sum_inner]
  simp only [pair,← Finset.mul_sum,div_eq_mul_inv]
  ring

def originalRadius (θ : Fin m → Neuron G) : ℝ := Real.sqrt (originalNormSq θ)
def originalSpeed (θ : Fin m → Neuron G) : ℝ := Real.sqrt (originalSpeedSq θ)

theorem original_radius_deriv (θ : ℝ → Fin m → Neuron G) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t)
    (nz : originalNormSq (θ t) ≠ 0) :
    HasDerivAt (fun s => originalRadius (θ s))
      (3*exactSignedMarginMass (θ t)/originalRadius (θ t)) t := by
  convert (original_energy_along_flow θ t hf).sqrt nz using 1 <;>
    simp only [originalRadius] <;> ring_nf

theorem original_radial_cauchy (θ : Fin m → Neuron G) (rpos : 0 < originalRadius θ) :
    3*exactSignedMarginMass θ/originalRadius θ ≤ originalSpeed θ := by
  have y := actual_radial_velocity θ
  have one : (∑ i, @inner ℝ _ _ (originalVelocity θ i) (packedNeuron θ i)) ≤
      ∑ i, ‖originalVelocity θ i‖ * ‖packedNeuron θ i‖ :=
    Finset.sum_le_sum (fun i _ => real_inner_le_norm _ _)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => ‖originalVelocity θ i‖) (fun i => ‖packedNeuron θ i‖)
  apply (div_le_iff₀ rpos).mpr
  change _ ≤ Real.sqrt (originalSpeedSq θ) * Real.sqrt (originalNormSq θ)
  have z := one.trans cs
  unfold originalVelocity at z
  rw [y] at z
  simpa only [originalSpeedSq,originalNormSq,exactSignedMarginMass,originalVelocity,
    div_eq_mul_inv,smul_eq_mul,mul_comm (((Fintype.card G : ℝ)^2)⁻¹),mul_assoc] using z

theorem original_flow_residual_tail [Nonempty G]
    (θ : ℝ → Fin m → Neuron G) (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t)
    (rp : ∀ t ∈ Icc a b, 0 < originalRadius (θ t))
    (lp : ∀ t ∈ Icc a b, 0 < loss (θ t))
    (Ap : ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc a b))
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc a b))
    (start : 0 < exactSoftMargin (θ a)) :
    (∫ t in a..b, fullResidual (θ t)) ≤
      (originalRadius (θ a))^2/(3*exactSoftMargin (θ a)) := by
  have hL (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => loss (θ s)) (-(originalSpeed (θ t)^2)) t := by
    have nn : 0 ≤ originalSpeedSq (θ t) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simpa only [originalSpeed,Real.sq_sqrt nn] using original_loss_dissipation θ t (hf t ht)
  have mon : AntitoneOn (fun s => loss (θ s)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hL t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hL t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hL t (interior_subset ht)).deriv]
      exact neg_nonpos.mpr (sq_nonneg _)
  have gp (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ exactSoftMargin (θ t) := by
    have hN : 0 < ((Fintype.card G : ℝ)^2) := by
      have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
      exact pow_pos c _
    have h := mon ⟨le_rfl,hab⟩ ht ht.1
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hN.le)
    have ep : 0 < Real.exp ((Fintype.card G : ℝ)^2 * loss (θ t)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hN (lp t ht)))
    have ll := Real.log_le_log ep (sub_le_sub_right e 1)
    unfold exactSoftMargin at start ⊢
    rw [totalTableLogLoss_eq] at start ⊢
    linarith
  exact original_residual_interval_after_positive_margin θ
    (fun t => originalRadius (θ t)) (fun t => originalSpeed (θ t)) a b hab
    (fun t ht => original_radius_deriv θ t (hf t ht) (by
      intro h
      have hp := rp t ht
      simp [originalRadius,h] at hp)) hL rp lp gp
    (fun t ht => original_radial_cauchy (θ t) (rp t ht)) Ap Pp start

#print axioms original_flow_residual_tail
#print axioms original_radius_deriv
#print axioms original_radial_cauchy
#print axioms original_energy_along_flow
#print axioms original_loss_dissipation
end
end MAIS.O53
