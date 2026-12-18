import O53GaussianBirthEnergyProbability

namespace MAIS.O53
open Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

def termMarginFailure (κ : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∑ z : G × G × G, ENNReal.ofReal
    (Var[gaussianNeuronCoordinate z.1 z.2.1 z.2.2; originalIndependentGaussianTriple 1] /
      ((m:ℝ)*(κ/(8*(Fintype.card G : ℝ)^2))^2))

def termEnergyFailure (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple 1] /
    ((m:ℝ)*(3*(Fintype.card G : ℝ))^2))

/-- The high-probability budget on every finite interval of the original
gradient flow. The bad event depends only on initialization, not on the
trajectory or the end time. No initial-energy or loss premise remains. -/
theorem original_gaussian_finite_training_budget :
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m → 1 < Fintype.card G →
        let M := κ*(m:ℝ)*τ^3/2
        Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
        2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ M →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
          termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m ∧
        ∀ x ∉ Bad, ∀ (θ : ℝ → Fin m → Neuron G) (T : ℝ), 0 ≤ T →
          (∀ i, packedNeuron (θ 0) i = embedRawTriple (x i)) →
          (∀ i t, t ∈ Icc 0 T → HasDerivAt
            (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
          (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
          ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
          ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc 0 T) →
          (∀ t ∈ Icc 0 T, 0 < loss (θ t)) →
          (∀ t ∈ Icc 0 T, 0 < originalRadius (θ t)) →
          (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ := by
  let K := 6*(Fintype.card G : ℝ)
  obtain ⟨B,κ,Bp,κp,p,pP,H⟩ := original_gaussian_conditional_residual_budget (G:=G) K
  refine ⟨B,κ,Bp,κp,p,pP,?_⟩
  intro τ m hτ hm hg M h1 h2
  obtain ⟨A,hA,X⟩ := H τ m hτ hm hg
  let U := {x : Fin m → RawTriple G | exactSoftMargin (sampleBornNeuron x) < -M}
  let V := {x : Fin m → RawTriple G | K*(m:ℝ)*τ^2 < originalNormSq (sampleBornNeuron x)}
  let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
  have hU : μ U ≤ termMarginFailure (G:=G) κ m :=
    original_born_margin_bad_at_entry_scale τ κ hτ κp m hm h2
  have hV : μ V ≤ termEnergyFailure (G:=G) m :=
    gaussian_born_total_energy_bad τ hτ m hm (by omega : 0 < Fintype.card G)
  refine ⟨(A ∪ U) ∪ V,?_,?_⟩
  · calc
      μ ((A ∪ U) ∪ V) ≤ μ (A ∪ U) + μ V := measure_union_le _ _
      _ ≤ μ A + μ U + μ V := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hA hU) hV
  · intro x hx θ T Tp init flow vel Pm Am lp rp
    have A₀ : x ∉ A := fun h => hx (Or.inl (Or.inl h))
    have U₀ : -M ≤ exactSoftMargin (sampleBornNeuron x) :=
      le_of_not_gt (fun h => hx (Or.inl (Or.inr h)))
    have V₀ : originalNormSq (sampleBornNeuron x) ≤ K*(m:ℝ)*τ^2 :=
      le_of_not_gt (fun h => hx (Or.inr h))
    have ident := original_packed_birth_identifies_state (θ 0) x init
    exact X x A₀ θ T Tp init flow vel Pm Am lp rp h1
      (ident.symm ▸ U₀) (ident.symm ▸ V₀)

open Filter in
theorem original_training_budget_failure_tends_to_zero
    (κ : ℝ) (hκ : 0 < κ) (p : G × G × Bool → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun m : ℕ =>
      (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
      termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m)
    atTop (𝓝 (0 : ℝ≥0∞)) := by
  have n : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have lin (c D : ℝ) (hD : 0 < D) :
      Tendsto (fun m : ℕ => ENNReal.ofReal (c/((m:ℝ)*D))) atTop (𝓝 (0 : ℝ≥0∞)) := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hD
    have g : Tendsto (fun m : ℕ => c/((m:ℝ)*D)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop H
    simpa using ENNReal.tendsto_ofReal g
  have M : Tendsto (termMarginFailure (G:=G) κ) atTop (𝓝 (0 : ℝ≥0∞)) := by
    unfold termMarginFailure
    simpa using tendsto_finsetSum Finset.univ (fun (j : G × G × G) _ =>
      lin (Var[gaussianNeuronCoordinate j.1 j.2.1 j.2.2; originalIndependentGaussianTriple 1])
        ((κ/(8*(Fintype.card G : ℝ)^2))^2) (by positivity))
  have V : Tendsto (termEnergyFailure (G:=G)) atTop (𝓝 (0 : ℝ≥0∞)) :=
    lin (Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple 1])
      ((3*(Fintype.card G : ℝ))^2) (by positivity)
  simpa using (((original_anchor_failure_bound_tends_to_zero p hp).add M).add V)

#print axioms original_training_budget_failure_tends_to_zero
#print axioms original_gaussian_finite_training_budget
end
end MAIS.O53
