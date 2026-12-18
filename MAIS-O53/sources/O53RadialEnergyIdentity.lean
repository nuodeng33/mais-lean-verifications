import O53PhysicalLossGradient
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

def packedNeuron (θ : Fin m → Neuron G) (i : Fin m) : JointPhysicalRaw G :=
  embedRawTriple ((θ i).u,(θ i).v,(θ i).w)

theorem original_margin_radial_pairing (θ : Fin m → Neuron G) (i : Fin m) (a b c : G) :
    @inner ℝ _ _ (packedMarginGradient (packedNeuron θ i) a b c) (packedNeuron θ i) =
    3 * margin ((θ i).u a + (θ i).v b) ((θ i).w (a*b) - (θ i).w c) := by
  rw [packed_margin_gradient_pairing]
  simp [packedX,packedY,packedNeuron,embedRawTriple,margin]
  ring

/-- The true radial velocity is the softmax-weighted original network margins,
not a sum of absolute margins or an independently assumed energy law. -/
theorem actual_radial_velocity (θ : Fin m → Neuron G) :
    (∑ i, @inner ℝ _ _ (packedResidualVector θ (packedNeuron θ i)) (packedNeuron θ i)) =
      3 * ((Fintype.card G : ℝ)^2)⁻¹ •
        (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
          scoreProb θ a b c * (logit θ a b (a*b) - logit θ a b c)) := by
  let g (i : Fin m) (a b c : G) := scoreProb θ a b c *
    margin ((θ i).u a + (θ i).v b) ((θ i).w (a*b) - (θ i).w c)
  have swap : (∑ i, ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), g i a b c) =
      ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
        scoreProb θ a b c * (logit θ a b (a*b) - logit θ a b c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp only [logit_margin_exact,Finset.mul_sum,g]
  have h (i : Fin m) (a b c : G) :
      scoreProb θ a b c *
        (3 * margin ((θ i).u a + (θ i).v b) ((θ i).w (a*b) - (θ i).w c)) = 3 * g i a b c := by
    unfold g
    ring
  simp only [packedResidualVector, real_inner_smul_left, sum_inner,
    original_margin_radial_pairing, smul_eq_mul, h]
  simp_rw [← Finset.mul_sum]
  rw [swap]
  ring

#print axioms original_margin_radial_pairing
#print axioms actual_radial_velocity
end
end MAIS.O53
