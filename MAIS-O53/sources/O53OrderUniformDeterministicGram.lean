import O53OrderUniformGaussianCore
open MeasureTheory Set
open scoped BigOperators ENNReal Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem paired_anchor_all_widths_by_order :
    let r := uniformAnchorRadius (Fintype.card G)

      ∀ (n : ℕ) (q : G → G → G → ℝ) (z : Fin n → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin n)),
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < r) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < r) →
      (3*s) * wrongSq q ≤ 2*(Fintype.card G : ℝ)^2 *
        ∑ i : Fin n, ‖weightedMargins q (z i)‖^2 := by
  classical
  intro r
  have H := paired_anchor_neighborhoods_by_order (G := G)
  intro n q z s hp hm hs hcounts hpN hmN
  let f : Fin n → ℝ := fun i => ‖weightedMargins q (z i)‖^2
  have hf : ∀ i, 0 ≤ f i := fun _ => sq_nonneg _
  choose up hup hupmin using fun a b => (hp a b).exists_min_image f (hcounts a b).1
  choose um hum hummin using fun a b => (hm a b).exists_min_image f (hcounts a b).2.1
  have hneigh := H q (fun a b => z (up a b)) (fun a b => z (um a b))
    (fun a b => ⟨hpN _ _ _ (hup a b), hmN _ _ _ (hum a b)⟩)
  change 3 * wrongSq q ≤ ∑ a : G, ∑ b : G, (f (up a b)+f (um a b)) at hneigh
  have lower (I : Finset (Fin n)) (i : Fin n) (hsI : s ≤ (I.card : ℝ)) (hi : ∀ j ∈ I, f i ≤ f j) :
      s * f i ≤ ∑ j ∈ I, f j := by
    calc
      _ ≤ (I.card : ℝ) * f i := mul_le_mul_of_nonneg_right hsI (hf i)
      _ = ∑ _j ∈ I, f i := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hi
  change _ ≤ _ * ∑ i : Fin n, f i
  calc
    (3*s)*wrongSq q = s*(3*wrongSq q) := by ring
    _ ≤ s * (∑ a : G, ∑ b : G, (f (up a b)+f (um a b))) :=
      mul_le_mul_of_nonneg_left hneigh hs
    _ ≤ ∑ a : G, ∑ b : G, ((∑ i ∈ hp a b, f i) + (∑ i ∈ hm a b, f i)) := by
      simp only [Finset.mul_sum,mul_add]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (lower _ _ (hcounts a b).2.2.1 (hupmin a b))
        (lower _ _ (hcounts a b).2.2.2 (hummin a b))
    _ ≤ ∑ _a : G, ∑ _b : G, ((∑ i : Fin n, f i) + (∑ i : Fin n, f i)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

theorem original_speed_gram_all_widths_by_order :
    let r := uniformAnchorRadius (Fintype.card G)

      ∀ (m : ℕ) (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < r) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < r) →
      τ^4 * ((3*s) * wrongSq (originalWrongWeights θ)) ≤
        2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ := by
  intro r
  have H := paired_anchor_all_widths_by_order (G := G)
  intro m θ τ z s hp hm E hs hcounts hpN hmN
  have hb := H m (originalWrongWeights θ) z s hp hm hs hcounts hpN hmN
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

theorem original_residual_speed_all_widths_by_order :
    let r := uniformAnchorRadius (Fintype.card G)

      ∀ (m : ℕ) (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < r) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < r) →
      τ^4 * ((3*s) * (fullResidual θ)^2) ≤
        2*(Fintype.card G : ℝ)^5 * originalSpeedSq θ := by
  intro r
  have H := original_speed_gram_all_widths_by_order (G := G)
  intro m θ τ z s hp hm E hs hcounts hpN hmN
  have H₀ := H m θ τ z s hp hm E hs hcounts hpN hmN
  have H₁ := mul_le_mul_of_nonneg_left (residual_sq_le_original_wrongSq θ)
    (by positivity : 0 ≤ τ^4*(3*s))
  have H₂ := mul_le_mul_of_nonneg_left H₀ (by positivity : 0 ≤ (Fintype.card G : ℝ)^3)
  calc
    _ ≤ τ^4 * (3*s) * ((Fintype.card G : ℝ)^3 * wrongSq (originalWrongWeights θ)) := by
      simpa only [mul_assoc] using H₁
    _ = (Fintype.card G : ℝ)^3 * (τ^4 * ((3*s) * wrongSq (originalWrongWeights θ))) := by ring
    _ ≤ (Fintype.card G : ℝ)^3 * (2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ) := H₂
    _ = _ := by ring

def orderAnchorClock (n : ℕ) : ℝ := min (1/(64*3)) (uniformAnchorRadius n/(16*3^2))
theorem orderAnchorClock_pos (n : ℕ) : 0 < orderAnchorClock n :=
  lt_min (by norm_num) (div_pos (uniformAnchorRadius_pos n) (by norm_num))

theorem original_early_speed_birth_all_widths_by_order [Nonempty G] :
    let δ := uniformAnchorRadius (Fintype.card G)
    let B := orderAnchorClock (Fintype.card G)
    let C : ℝ := 3
      ∀ (m : ℕ) (θ : ℝ → Fin m → Neuron G) (τ T : ℝ) (x : Fin m → JointPhysicalRaw G)
        (s : ℝ) (hp hm : G → G → Finset (Fin m)),
      0 < τ → 0 ≤ T →
      (∀ i, packedNeuron (θ 0) i = τ • x i) →
      (∀ i t, t ∈ Icc 0 T → HasDerivAt
        (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
      (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
      ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (∫ v in 0..t, fullResidual (θ v)) ≤ B/τ) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → 0 < ‖x i‖ ∧ ‖x i‖ ≤ C ∧
        ‖x i - pairedAnchor a b 1‖ < δ/2) →
      (∀ a b i, i ∈ hm a b → 0 < ‖x i‖ ∧ ‖x i‖ ≤ C ∧
        ‖x i - pairedAnchor a b (-1)‖ < δ/2) →
      ∀ t ∈ Icc 0 T, τ^4 * ((3*s) * (fullResidual (θ t))^2) ≤
        2*(Fintype.card G : ℝ)^5 * originalSpeedSq (θ t) := by
  intro δ B C
  have H := original_residual_speed_all_widths_by_order (G := G)
  have hC : 0 < C := by dsimp [C]; norm_num
  have hB : 0 < B := orderAnchorClock_pos _
  have hroom : 8*B*C^2 ≤ δ/2 := by
    have h : B ≤ δ/(16*C^2) := min_le_right _ _
    nlinarith [(le_div_iff₀ (by positivity : 0 < 16*C^2)).mp h]
  have hguard : 32*B*C < 1 := by
    have h : B ≤ 1/(64*C) := min_le_left _ _
    nlinarith [(le_div_iff₀ (by positivity : 0 < 64*C)).mp h]
  intro m θ τ T x s hp hm hτ hT hx flow hv hc budget hs Hc Hp Hm t ht
  let z (i : Fin m) := τ⁻¹ • packedNeuron (θ t) i
  have e (i : Fin m) : packedNeuron (θ t) i = τ • z i := by
    simp [z,smul_smul,mul_inv_cancel₀ hτ.ne']
  apply H m (θ t) τ z s hp hm e hs Hc
  · intro a b i hi
    obtain ⟨hnz,hn,hb⟩ := Hp a b i hi
    exact original_early_anchor_stays θ i B τ T C δ hT hB.le hτ hC.le (flow i)
      (hv i) hc budget (x i) (pairedAnchor a b 1) (hx i) hnz hn hb hguard
      hroom t ht
  · intro a b i hi
    obtain ⟨hnz,hn,hb⟩ := Hm a b i hi
    exact original_early_anchor_stays θ i B τ T C δ hT hB.le hτ hC.le (flow i)
      (hv i) hc budget (x i) (pairedAnchor a b (-1)) (hx i) hnz hn hb hguard
      hroom t ht

#print axioms original_early_speed_birth_all_widths_by_order
end
end MAIS.O53
