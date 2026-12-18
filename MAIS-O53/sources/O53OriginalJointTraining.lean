import O53OriginalConcurrentCones
import O53OriginalGlobalGaussianBudget

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_gaussian_training_with_persistent_populations {J : Type*} [Fintype J]
    (U : J → Set (RawTriple G)) (ho : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty)
    (nonzero : ∀ j x, x ∈ U j → 0 < ‖embedRawTriple x‖)
    (hom : ∀ j {x : RawTriple G}, x ∈ U j → ∀ a : ℝ, 0 < a → a • x ∈ U j)
    :
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ (p : G × G × Bool → ℝ) (q : J → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m → 1 < Fintype.card G →
        let M := κ*(m:ℝ)*τ^3/2
        Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
        2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ M →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
          termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m +
          (∑ j, ENNReal.ofReal (4*(1-q j)/((m:ℝ)*q j))) ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) ∧
          (∀ T ≥ 0, (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          (∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))) ≤
            ENNReal.ofReal ((5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          ∀ j, ∃ I : Finset (Fin m), (m:ℝ)*q j/2 ≤ (I.card:ℝ) ∧
            ∀ i∈I, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ U j) ∧
              ∃ y ∈ U j, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y)) := by
  obtain ⟨B,κ,hB,hκ,p,hp,H⟩ := original_gaussian_global_training_budget (G:=G)
  let D := 5*B+2*(6*(Fintype.card G : ℝ))/(3*κ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨q,hq,K⟩ := original_concurrent_cone_populations U ho hne nonzero hom D hD
  refine ⟨B,κ,hB,hκ,p,q,hp,hq,?_⟩
  intro τ m hτ hm hg M e₁ e₂
  obtain ⟨A,hA,hGood⟩ := H τ m hτ hm hg e₁ e₂
  obtain ⟨C,hC,hPop⟩ := K τ m hτ hm
  refine ⟨A ∪ C, (measure_union_le A C).trans (add_le_add hA hC),?_⟩
  intro x hx
  obtain ⟨θ,ini,ode,finite,inf⟩ := hGood x (fun a => hx (Or.inl a))
  exact ⟨θ,ini,ode,finite,inf,hPop x (fun c => hx (Or.inr c)) θ ini hg ode finite⟩

#print axioms original_gaussian_training_with_persistent_populations
end
end MAIS.O53
