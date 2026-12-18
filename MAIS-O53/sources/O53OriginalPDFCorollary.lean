import O53OriginalCorollaryProbability
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

abbrev OriginalBirths (G : Type*) (m : ℕ) := Fin m → RawTriple G

def originalWidthLaw (G : Type*) [Group G] [Fintype G] (τ : ℝ) (m : ℕ) :
    Measure (OriginalBirths G m) :=
  independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m

instance instOriginalWidthLawProbability (τ : ℝ) (m : ℕ) :
    IsProbabilityMeasure (originalWidthLaw G τ m) := by
  unfold originalWidthLaw independentSamples originalIndependentGaussianTriple gaussianChannel
  infer_instance

def originalPurityFraction {m : ℕ} (U : Submodule ℝ (PhysicalWeights G)) (δ : ℝ)
    (θ : ℝ → Fin m → Neuron G) (t : ℝ) : ℝ :=
  ((paperPureIndices U δ (θ t)).card : ℝ)/m

/-- PDF Corollary 3.4: the sum-to-one and tolerance-independence
obstructions are separate. Inner limits are hypotheses, not
interchanged with the width limit. -/
theorem original_O53_two_obstructions
    (na : ∃ a b : G, a*b ≠ b*a)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    ∀ τ : ℝ, 0 < τ →
    let μ := originalWidthLaw G τ
    ∀ (θ : ∀ m, OriginalBirths G m → ℝ → Fin m → Neuron G),
      (∀ m x, θ m x 0 = sampleBornNeuron x) →
      (∀ m x, OriginalTrajectory (θ m x)) →
      (∀ (X : Fin n → ∀ m, OriginalBirths G m → ℝ) (c : Fin n → ℝ),
        (∀ m, ∀ᵐ x ∂μ m, ∀ i,
          Tendsto (originalPurityFraction (U i) δ (θ m x)) atTop (𝓝 (X i m x))) →
        (∀ i, WidthProbabilityConverges μ (X i) (c i)) →
        ∑ i, c i ≠ 1) ∧
      (∀ (i : Fin n) (X Y : ∀ m, OriginalBirths G m → ℝ) (c : ℝ),
        (∀ m, ∀ᵐ x ∂μ m,
          Tendsto (originalPurityFraction (U i) δ₁ (θ m x)) atTop (𝓝 (X m x)) ∧
          Tendsto (originalPurityFraction (U i) δ₂ (θ m x)) atTop (𝓝 (Y m x))) →
        WidthProbabilityConverges μ X c → WidthProbabilityConverges μ Y c → False) := by
  obtain ⟨n,hN,f,pair,cover,p,q,hp,hq,H⟩ :=
    original_three_claims_high_probability_with_pure_endpoints na δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  refine ⟨n,hN,f,pair,cover,?_⟩
  intro U τ hτ μ θ init flow
  obtain ⟨ε,hε,Ev⟩ := H τ hτ
  have ce : ∀ᶠ m in atTop, ∃ Bad : Set (OriginalBirths G m),
      μ m Bad ≤ ε m ∧
      ∀ x ∉ Bad,
        (∀ t ≥ 0, ∑ i, originalPurityFraction (U i) δ (θ m x) t ≤ 1-q none/2) ∧
        ∀ i t, 0 ≤ t → q (some (.inr i))/2 ≤
          originalPurityFraction (U i) δ₂ (θ m x) t - originalPurityFraction (U i) δ₁ (θ m x) t := by
    filter_upwards [Ev] with m em
    obtain ⟨Bad,_,bound,good⟩ := em
    refine ⟨Bad,bound,?_⟩
    intro x hx
    obtain ⟨ψ,hInit,hFlow,_,_,_,_,_,_,cap,_,gap⟩ := good x hx
    have same := original_trajectory_unique_nonneg (flow m x) hFlow ((init m x).trans hInit.symm)
    refine ⟨fun t ht => ?_,fun i t ht => ?_⟩
    · simpa only [originalPurityFraction,same ht] using cap t ht
    · simpa only [originalPurityFraction,same ht] using gap i t ht
  constructor
  · intro X c inner outer sum
    have hgap : ∀ᶠ m : ℕ in atTop, ∃ Bad : Set (OriginalBirths G m),
        μ m Bad ≤ ε m ∧ ∀ᵐ x ∂μ m, x ∉ Bad → q none/2 ≤ |(∑ i, X i m x)-1| := by
      filter_upwards [ce] with m em
      obtain ⟨Bad,hB,good⟩ := em
      refine ⟨Bad,hB,?_⟩
      filter_upwards [inner m] with x hx hxB
      have b := original_sum_at_inner_limits
        (fun i => originalPurityFraction (U i) δ (θ m x)) (fun i => X i m x)
        (1-q none/2) hx (good x hxB).1
      have d := neg_le_abs ((∑ i, X i m x)-1)
      linarith
    have out := width_probability_finite_sum μ X c outer
    rw [sum] at out
    exact moving_measure_fixed_gap_contradiction μ _ 1 (q none/2) (half_pos (hq none)) ε hε hgap out
  · intro i X Y c inner lower upper
    have hgap : ∀ᶠ m : ℕ in atTop, ∃ Bad : Set (OriginalBirths G m),
        μ m Bad ≤ ε m ∧ ∀ᵐ x ∂μ m, x ∉ Bad →
          q (some (.inr i))/2 ≤ |(Y m x-X m x)-0| := by
      filter_upwards [ce] with m em
      obtain ⟨Bad,hB,good⟩ := em
      refine ⟨Bad,hB,?_⟩
      filter_upwards [inner m] with x hx hxB
      have b := original_gap_at_inner_limits
        (originalPurityFraction (U i) δ₁ (θ m x))
        (originalPurityFraction (U i) δ₂ (θ m x)) (X m x) (Y m x)
        (q (some (.inr i))/2) hx.1 hx.2 ((good x hxB).2 i)
      exact b.trans (by simpa only [sub_zero] using le_abs_self (Y m x-X m x))
    have out := width_probability_sub μ Y X c c upper lower
    rw [sub_self] at out
    exact moving_measure_fixed_gap_contradiction μ _ 0 (q (some (.inr i))/2)
      (half_pos (hq _)) ε hε hgap out
#print axioms original_O53_two_obstructions
end
end MAIS.O53
