import O53OriginalNoBlowupEnergy

namespace MAIS.O53
open Set
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}

theorem original_energy_along_scalar_flow (θ : ℝ → Fin m → Neuron G) (s t : ℝ)
    (hf : ∀ i, HasDerivAt (fun u => packedNeuron (θ u) i) (s • originalVelocity (θ t) i) t) :
    HasDerivAt (fun u => originalNormSq (θ u)) (s*(6*exactSignedMarginMass (θ t))) t := by
  have base := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i).norm_sq)
  have y := actual_radial_velocity (θ t)
  have id :
      (∑ i, 2 * @inner ℝ _ _ (packedNeuron (θ t) i) (s • originalVelocity (θ t) i)) =
      s*(6*exactSignedMarginMass (θ t)) := by
    have E : (∑ i, 2 * @inner ℝ _ _ (packedNeuron (θ t) i) (s • originalVelocity (θ t) i)) =
        (2*s)*(∑ i, @inner ℝ _ _ (originalVelocity (θ t) i) (packedNeuron (θ t) i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right,real_inner_comm (packedNeuron (θ t) i)]
      simp [mul_assoc]
    rw [E]
    simp only [originalVelocity]
    rw [y]
    simp only [exactSignedMarginMass,div_eq_mul_inv,smul_eq_mul]
    ring
  rw [← id]
  exact base

theorem original_scalar_flow_energy_upper (θ : ℝ → Fin m → Neuron G) (χ : ℝ→ℝ)
    (a b : ℝ) (hab : a ≤ b) (hG : 1 < Fintype.card G)
    (hχ : ∀ t∈Icc a b, χ t ∈ Icc (0:ℝ) 1)
    (hf : ∀ t∈Icc a b, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (χ t • originalVelocity (θ t) i) t) :
    originalNormSq (θ b) ≤ originalNormSq (θ a) +
      6*((Fintype.card G-1 : ℕ):ℝ)*(b-a) := by
  let C : ℝ := 6*((Fintype.card G-1 : ℕ):ℝ)
  let g := fun t : ℝ => originalNormSq (θ t)-C*t
  have D (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt g (χ t*(6*exactSignedMarginMass (θ t))-C) t := by
    have c' : HasDerivAt (fun u : ℝ => C*u) C t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul C
    exact (original_energy_along_scalar_flow θ (χ t) t (hf t ht)).sub c'
  have mono : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (D t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (D t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have K := (hχ t (interior_subset ht))
      rw [(D t (interior_subset ht)).deriv]
      have Cn : 0 ≤ C := by dsimp [C]; positivity
      have A := original_margin_mass_global_upper (θ t) hG
      have J : 6*exactSignedMarginMass (θ t) ≤ C := by dsimp [C]; linarith only [A]
      linarith only [(mul_le_mul_of_nonneg_left J K.1).trans (mul_le_of_le_one_left Cn K.2)]
  have h := mono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp [g,C] at h
  linarith only [h]

/-- A bounded-horizon solution of an auxiliary cutoff field stays inside the
ball where it is exactly an original solution. There is no first-hit assumption. -/
theorem original_flow_from_cutoff_on_window (θ : ℝ → Fin m → Neuron G) (χ : ℝ→ℝ)
    (T R2 : ℝ) (hG : 1 < Fintype.card G)
    (hb : originalNormSq (θ 0)+6*((Fintype.card G-1 : ℕ):ℝ)*T < R2)
    (hχ : ∀ t∈Icc 0 T, χ t ∈ Icc (0:ℝ) 1)
    (one : ∀ t∈Icc 0 T, originalNormSq (θ t) ≤ R2 → χ t=1)
    (hf : ∀ t∈Icc 0 T, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (χ t • originalVelocity (θ t) i) t) :
    ∀ t∈Icc 0 T, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t := by
  intro t ht i
  have sub : Icc 0 t ⊆ Icc 0 T := fun _ hx => ⟨hx.1,hx.2.trans ht.2⟩
  have E := original_scalar_flow_energy_upper θ χ 0 t ht.1 hG
    (fun v hv => hχ v (sub hv)) (fun v hv => hf v (sub hv))
  have pos : 0 ≤ 6*((Fintype.card G-1 : ℕ):ℝ) := by positivity
  have Er : originalNormSq (θ t) ≤ R2 := by
    have J := mul_le_mul_of_nonneg_left ht.2 pos
    have K := hb
    linarith only [E,J,K]
  simpa only [one t ht Er,one_smul] using hf t ht i

#print axioms original_energy_along_scalar_flow
#print axioms original_scalar_flow_energy_upper
#print axioms original_flow_from_cutoff_on_window
end
end MAIS.O53
