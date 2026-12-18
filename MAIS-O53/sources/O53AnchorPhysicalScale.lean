import O53AnchorHitAggregation
import O53JointTrainingEnergy
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

omit [Fintype G] in
theorem margin_gradient_scale (τ : ℝ) (z : JointPhysicalRaw G) (a b c : G) :
    packedMarginGradient (τ • z) a b c = τ^2 • packedMarginGradient z a b c := by
  ext j
  simp only [packedMarginGradient,packedX,packedY,PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,
    EuclideanSpace.single,PiLp.single_apply]
  split_ifs <;> ring

theorem weighted_margins_scale (q : G → G → G → ℝ) (τ : ℝ) (z : JointPhysicalRaw G) :
    weightedMargins q (τ • z) = τ^2 • weightedMargins q z := by
  unfold weightedMargins
  simp_rw [margin_gradient_scale,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  exact Finset.sum_congr rfl (fun c _ => smul_comm _ _ _)

def originalWrongWeights (θ : Fin m → Neuron G) (a b c : G) : ℝ :=
  ((Fintype.card G : ℝ)^2)⁻¹ * scoreProb θ a b c

theorem actual_velocity_weighted (θ : Fin m → Neuron G) (i : Fin m) :
    originalVelocity θ i = weightedMargins (originalWrongWeights θ) (packedNeuron θ i) := by
  unfold originalVelocity packedResidualVector weightedMargins originalWrongWeights
  simp_rw [Finset.smul_sum,mul_smul]

/-- Deterministic empirical estimate on the exact original physical speed;
only the occupancy of the standardized parameter neighborhoods is assumed. -/
theorem original_speed_gram_from_hits :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      τ^4 * ((3*s) * wrongSq (originalWrongWeights θ)) ≤
        2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ := by
  obtain ⟨rp,rm,hpos,H⟩ := paired_anchor_hit_aggregation (G := G) (ι := Fin m)
  refine ⟨rp,rm,hpos,?_⟩
  intro θ τ z s hp hm E hs hcounts hpN hmN
  have hb := H (originalWrongWeights θ) z s hp hm hs hcounts hpN hmN
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ τ^4)).trans
  apply le_of_eq
  have Eh : originalSpeedSq θ = τ^4 *
      ∑ i, ‖weightedMargins (originalWrongWeights θ) (z i)‖^2 := by
    unfold originalSpeedSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actual_velocity_weighted,E i,weighted_margins_scale,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg τ)]
    ring
  rw [Eh]; ring

#print axioms original_speed_gram_from_hits

/-- A width-independent comparison of the original residual mass with the
squared coefficient mass, using n³ as a simple upper bound on wrong classes. -/
theorem residual_sq_le_original_wrongSq (θ : Fin m → Neuron G) :
    (fullResidual θ)^2 ≤ (Fintype.card G : ℝ)^3 * wrongSq (originalWrongWeights θ) := by
  classical
  let q := originalWrongWeights θ
  let f : G × (G × G) → ℝ := fun t => if t.2.2 = t.1*t.2.1 then 0 else q t.1 t.2.1 t.2.2
  have Q : (∑ t, f t) = fullResidual θ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have E (a b : G) : (∑ c : G, if c = a*b then 0 else q a b c) =
        ∑ c ∈ Finset.univ.erase (a*b), q a b c := by
      have h := Finset.sum_erase_add Finset.univ
        (fun c => if c = a*b then 0 else q a b c) (Finset.mem_univ (a*b))
      simp only [ite_true, add_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun (c : G) hc => by have hn : c ≠ a*b := Finset.ne_of_mem_erase hc; simp [hn])
    simp only [f]
    simp_rw [E, q, originalWrongWeights, ← Finset.mul_sum]
    rw [← fullResidual_wrong_sum θ, div_eq_mul_inv, mul_comm]
  have S : (∑ t, f t ^ 2) = wrongSq q := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold wrongSq
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hf (c : G) : f (a,b,c)^2 = if c = a*b then 0 else (q a b c)^2 := by
      simp only [f]; split_ifs <;> norm_num
    simp_rw [hf]
    have h := Finset.sum_erase_add Finset.univ
      (fun c => if c = a*b then 0 else (q a b c)^2) (Finset.mem_univ (a*b))
    simp only [ite_true, add_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun (c : G) hc => by have hn : c ≠ a*b := Finset.ne_of_mem_erase hc; simp [hn])
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H
  rw [Q,S] at H
  have e : (Fintype.card (G × (G × G)) : ℝ) = (Fintype.card G : ℝ)^3 := by
    simp [Fintype.card_prod,Nat.cast_mul]; ring
  exact e ▸ H

theorem original_residual_speed_of_hits :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      τ^4 * ((3*s) * (fullResidual θ)^2) ≤
        2*(Fintype.card G : ℝ)^5 * originalSpeedSq θ := by
  obtain ⟨rp,rm,hpos,H⟩ := original_speed_gram_from_hits (G := G) (m := m)
  refine ⟨rp,rm,hpos,?_⟩
  intro θ τ z s hp hm E hs hcounts hpN hmN
  have H₀ := H θ τ z s hp hm E hs hcounts hpN hmN
  have H₁ := mul_le_mul_of_nonneg_left (residual_sq_le_original_wrongSq θ)
    (by positivity : 0 ≤ τ^4*(3*s))
  have H₂ := mul_le_mul_of_nonneg_left H₀ (by positivity : 0 ≤ (Fintype.card G : ℝ)^3)
  calc
    _ ≤ τ^4 * (3*s) * ((Fintype.card G : ℝ)^3 * wrongSq (originalWrongWeights θ)) := by
      simpa only [mul_assoc] using H₁
    _ = (Fintype.card G : ℝ)^3 * (τ^4 * ((3*s) * wrongSq (originalWrongWeights θ))) := by ring
    _ ≤ (Fintype.card G : ℝ)^3 * (2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ) := H₂
    _ = _ := by ring

#print axioms original_residual_speed_of_hits
#print axioms residual_sq_le_original_wrongSq
end
end MAIS.O53
