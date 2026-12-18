import O53OriginalMixedCount
import O53OriginalTrainingLimits

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_three_claims_for_orbit_family {I : Type*} [Fintype I] [Nontrivial I]
    (dim : I → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    (nt : ∀ i, ∃ g, ρ i g ≠ ρ i 1)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let U := actualOrbitBlocks dim ρ
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ (p : G × G × Bool → ℝ) (q : Option (I ⊕ I) → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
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
          Tendsto (fun t => loss (θ t)) atTop (𝓝 0) ∧
          (∀ a b c : G, c ≠ a*b →
            Tendsto (fun t => logit (θ t) a b (a*b)-logit (θ t) a b c) atTop atTop) ∧
          Tendsto (fun t => originalRadius (θ t)) atTop atTop ∧
          (∃ S : Finset (Fin m), (m:ℝ)*q none/2 ≤ (S.card:ℝ) ∧
            ∀ i∈S, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ mixedOpen U δ) ∧
              ∃ y ∈ mixedOpen U δ, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ t ≥ 0, (∑ i, ((paperPureIndices (U i) δ (θ t)).card:ℝ)/m) ≤ 1-q none/2) ∧
          (∀ i, ∃ S : Finset (Fin m), (m:ℝ)*q (some (.inl i))/2 ≤ (S.card:ℝ) ∧
            ∀ k ∈ S, ∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  classical
  intro U
  let V := originalClaimCones U δ δ₁ δ₂
  obtain ⟨ho,hne,hn,hh⟩ := originalClaimCones_qualified dim ρ simple distinct distinctConj nt
    δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  obtain ⟨B,κ,hB,hκ,p,q,hp,hq,H⟩ := original_gaussian_training_with_persistent_populations V ho hne hn hh
  refine ⟨B,κ,hB,hκ,p,q,hp,hq,?_⟩
  intro τ m hτ hm hG M e₁ e₂
  obtain ⟨Bad,hBad,good⟩ := H τ m hτ hm hG e₁ e₂
  refine ⟨Bad,hBad,?_⟩
  intro x hx
  obtain ⟨θ,init,ode,fin,inf,pop⟩ := good x hx
  have L := original_loss_tendsto_zero_of_finite_budget θ hG _ ode fin
  refine ⟨θ,init,ode,fin,inf,L,original_margins_tendsto_top_of_loss_zero θ hG L,
    original_radius_tendsto_top_of_loss_zero θ hG L,pop none,?_,?_,?_⟩
  · intro t ht
    obtain ⟨S,pS,hs⟩ := pop none
    exact original_mixed_fraction_ceiling U
      (fun i j ne x hx => actualOrbitBlocks_orthogonal dim ρ simple distinct distinctConj (Ne.symm ne) hx)
      δ δsmall hm (θ t) S (q none) pS (fun i hi => (hs i hi).1 t ht)
  · intro i
    obtain ⟨S,pS,hs⟩ := pop (some (.inl i))
    refine ⟨S,pS,fun k hk t ht => ?_⟩
    exact (strict_band_region_separates_original_thresholds (U i) (δ/2) δ _ ((hs k hk).1 t ht)).1
  · intro i t ht
    obtain ⟨S,pS,hs⟩ := pop (some (.inr i))
    exact original_band_fraction_gap (U i) δ₁ δ₂ h₁₂.le hm (θ t) S (q (some (.inr i))) pS
      (fun k hk => (hs k hk).1 t ht)

#print axioms original_three_claims_for_orbit_family
end
end MAIS.O53
