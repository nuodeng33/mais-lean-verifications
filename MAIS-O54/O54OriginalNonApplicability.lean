import O53OriginalPDFCorollary
open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The constants presupposed by A5 Question 5.4 cannot exist in its original
model. Already a *single* admissible tolerance is incompatible with normalization.
This says nothing about an unnormalized, conditioned or threshold-specific profile. -/
theorem original_O54_no_normalized_selection_constants
    (na : ∃ a b : G, a*b ≠ b*a) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    ∀ τ : ℝ, 0 < τ →
    ∀ (θ : ∀ m, OriginalBirths G m → ℝ → Fin m → Neuron G),
      (∀ m x, θ m x 0 = sampleBornNeuron x) →
      (∀ m x, OriginalTrajectory (θ m x)) →
      ¬ ∃ (c : Fin n → ℝ) (X : Fin n → ∀ m, OriginalBirths G m → ℝ),
        (∑ i, c i) = 1 ∧
        (∀ m, ∀ᵐ x ∂originalWidthLaw G τ m, ∀ i,
          Tendsto (originalPurityFraction (U i) δ (θ m x)) atTop (𝓝 (X i m x))) ∧
        (∀ i, WidthProbabilityConverges (originalWidthLaw G τ) (X i) (c i)) := by
  obtain ⟨n,hn,f,hpair,hcover,H⟩ := original_O53_two_obstructions na δ (1/8) (1/4)
    hδ hsmall (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n,hn,f,hpair,hcover,?_⟩
  intro U τ hτ θ hinit hflow e
  obtain ⟨c,X,hsum,hin,hout⟩ := e
  exact ((H τ hτ θ hinit hflow).1 X c hin hout) hsum

#print axioms original_O54_no_normalized_selection_constants
end
end MAIS.O53
