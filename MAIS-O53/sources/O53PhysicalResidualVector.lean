import O53PhysicalMarginVector
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

/-- The physical negative-gradient candidate, defined directly with actual
network scores and the genuine single-margin gradient vector. -/
def packedResidualVector (θ : Fin m → Neuron G) (z : JointPhysicalRaw G) :
    JointPhysicalRaw G :=
  ((Fintype.card G : ℝ)^2)⁻¹ •
    (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
      scoreProb θ a b c • packedMarginGradient z a b c)

theorem packed_residual_vector_bound (θ : Fin m → Neuron G) (z : JointPhysicalRaw G) :
    ‖packedResidualVector θ z‖ ≤ 4*‖z‖^2 * fullResidual θ := by
  unfold packedResidualVector
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
      scoreProb θ a b c • packedMarginGradient z a b c‖ ≤
      ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
        (4*‖z‖^2)*scoreProb θ a b c := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro c hc
    have hp : 0 ≤ scoreProb θ a b c := classWeight_nonneg (logit θ a b) c
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,mul_comm (4*‖z‖^2)]
    exact mul_le_mul_of_nonneg_left
      (packed_margin_grad_norm_bound z a b c (Ne.symm (Finset.mem_erase.mp hc).1)) hp
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  simp_rw [← Finset.mul_sum]
  rw [← fullResidual_wrong_sum, div_eq_mul_inv]
  exact le_of_eq (by ring)

#print axioms packed_residual_vector_bound
end
end MAIS.O53
