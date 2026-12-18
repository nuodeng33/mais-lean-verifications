import O53OriginalAllOrbitClaims

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_three_claims_high_probability
    (na : ∃ a b : G, a*b ≠ b*a)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ (p : G × G × Bool → ℝ) (q : Option (Fin n ⊕ Fin n) → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∃ Bad : Set (Fin m → RawTriple G),
        MeasurableSet Bad ∧
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤ ε m ∧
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
  obtain ⟨n,hn,f,pair,cover,B,κ,hB,hκ,p,q,hp,hq,H⟩ :=
    original_three_claims_all_orbits na δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  refine ⟨n,hn,f,pair,cover,B,κ,hB,hκ,p,q,hp,hq,?_⟩
  intro τ hτ
  let ε : ℕ → ℝ≥0∞ := fun m =>
    (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
      termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m +
    (∑ j, ENNReal.ofReal (4*(1-q j)/((m:ℝ)*q j)))
  have cone : Tendsto (fun m : ℕ => (∑ j, ENNReal.ofReal (4*(1-q j)/((m:ℝ)*q j))))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have Hsum : Tendsto (fun m : ℕ => (∑ j, ENNReal.ofReal (4*(1-q j)/((m:ℝ)*q j))))
        atTop (𝓝 (∑ _ : Option (Fin n ⊕ Fin n), (0:ℝ≥0∞))) := by
      apply tendsto_finsetSum
      intro j _
      have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (hq j)
      have g : Tendsto (fun m : ℕ => 4*(1-q j)/((m:ℝ)*q j)) atTop (𝓝 (0:ℝ)) :=
        tendsto_const_nhds.div_atTop t
      simpa using ENNReal.tendsto_ofReal g
    simpa using Hsum
  have ep : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (original_training_budget_failure_tends_to_zero κ hκ p hp).add cone
  refine ⟨ε,ep,?_⟩
  have width_top : Tendsto (fun m : ℕ => κ*(m:ℝ)*τ^3/2) atTop atTop := by
    have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
      (show 0<κ*τ^3/2 by positivity)
    apply t.congr
    intro m
    ring
  filter_upwards
    [eventually_gt_atTop (0:ℕ),
     (tendsto_atTop.1 width_top) (Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))),
     (tendsto_atTop.1 width_top) (2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ))]
    with m hm h₁ h₂
  obtain ⟨Bad,bound,good⟩ := H τ m hτ hm h₁ h₂
  let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
  refine ⟨toMeasurable μ Bad,measurableSet_toMeasurable _ _,?_,?_⟩
  · rwa [measure_toMeasurable]
  · intro x hx
    exact good x (fun hy => hx (subset_toMeasurable μ _ hy))

#print axioms original_three_claims_high_probability
end
end MAIS.O53
