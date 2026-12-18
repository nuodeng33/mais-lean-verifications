import O53OriginalUniformFinal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators ProbabilityTheory
namespace MAIS.O53
noncomputable section
set_option maxHeartbeats 600000
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_three_claims_for_orbit_family_with_pure_endpoints {I : Type*} [Fintype I] [Nontrivial I]
    (dim : I → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    (nt : ∀ i, ∃ g, ρ i g ≠ ρ i 1)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let U := actualOrbitBlocks dim ρ
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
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
            ∀ k ∈ S, (∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
              ∃ y : RawTriple G, paperPure (U i) δ y.1 y.2.1 y.2.2 ∧
                Tendsto (fun t => packedNeuron (θ t) k) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  intro U B κ
  classical
  let V := originalClaimCones U δ δ₁ δ₂
  obtain ⟨ho,hne,hn,hh⟩ := originalClaimCones_qualified dim ρ simple distinct distinctConj nt
    δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  obtain ⟨p,q,hp,hq,H⟩ := original_gaussian_training_with_persistent_populations_by_order V ho hne hn hh
  refine ⟨p,q,hp,hq,?_⟩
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
    refine ⟨S,pS,fun k hk => ⟨?_,?_⟩⟩
    · intro t ht
      exact (strict_band_region_separates_original_thresholds (U i) (δ/2) δ _ ((hs k hk).1 t ht)).1
    · obtain ⟨y,hy,lim⟩ := (hs k hk).2
      exact ⟨y,(strict_band_region_separates_original_thresholds (U i) (δ/2) δ _ hy).1,lim⟩
  · intro i t ht
    obtain ⟨S,pS,hs⟩ := pop (some (.inr i))
    exact original_band_fraction_gap (U i) δ₁ δ₂ h₁₂.le hm (θ t) S (q (some (.inr i))) pS
      (fun k hk => (hs k hk).1 t ht)

theorem original_three_claims_all_orbits_with_pure_endpoints
    (na : ∃ a b : G, a*b ≠ b*a)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
      ∃ (p : G × G × Bool → ℝ) (q : Option (Fin n ⊕ Fin n) → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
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
            ∀ k ∈ S, (∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
              ∃ y : RawTriple G, paperPure (U i) δ y.1 y.2.1 y.2.2 ∧
                Tendsto (fun t => packedNeuron (θ t) k) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  obtain ⟨a,b,ne⟩ := na
  have big := noncommuting_group_has_four a b ne
  have a₁ : a ≠ 1 := fun e => ne (by simp [e])
  obtain ⟨n,n₂,f,hf,cover⟩ := complete_original_orbit_family big a a₁
  have d (i j : Fin n) (ne : i ≠ j) := OriginalOrbitLabel.orthogonal_iff.mp (hf ne)
  letI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩⟩
  refine ⟨n,n₂,f,hf,cover,?_⟩
  intro B κ
  obtain ⟨p,q,hp,hq,H⟩ := original_three_claims_for_orbit_family_with_pure_endpoints
    (fun i => (f i).dim) (fun i => (f i).rep) (fun i => (f i).simple)
    (fun i j ne => (d i j ne).1) (fun i j ne => (d i j ne).2) (fun i => (f i).nt)
    δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  exact ⟨p,q,hp,hq,
    fun τ m hτ hm => H τ m hτ hm (by omega)⟩

theorem original_three_claims_high_probability_with_pure_endpoints
    (na : ∃ a b : G, a*b ≠ b*a)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
      ∃ (p : G × G × Bool → ℝ) (q : Option (Fin n ⊕ Fin n) → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∃ Bad : Set (Fin m → RawTriple G),
        MeasurableSet Bad ∧
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤ ε m ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) ∧
          (∀ T ≥ 0, (∫ v in 0..T, fullResidual (θ v)) ≤ orderResidualConstant (Fintype.card G)/τ) ∧
          (∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))) ≤
            ENNReal.ofReal (orderResidualConstant (Fintype.card G)/τ) ∧
          Tendsto (fun t => loss (θ t)) atTop (𝓝 0) ∧
          (∀ a b c : G, c ≠ a*b →
            Tendsto (fun t => logit (θ t) a b (a*b)-logit (θ t) a b c) atTop atTop) ∧
          Tendsto (fun t => originalRadius (θ t)) atTop atTop ∧
          (∃ S : Finset (Fin m), (m:ℝ)*q none/2 ≤ (S.card:ℝ) ∧
            ∀ i∈S, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ mixedOpen U δ) ∧
              ∃ y ∈ mixedOpen U δ, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ t ≥ 0, (∑ i, ((paperPureIndices (U i) δ (θ t)).card:ℝ)/m) ≤ 1-q none/2) ∧
          (∀ i, ∃ S : Finset (Fin m), (m:ℝ)*q (some (.inl i))/2 ≤ (S.card:ℝ) ∧
            ∀ k ∈ S, (∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
              ∃ y : RawTriple G, paperPure (U i) δ y.1 y.2.1 y.2.2 ∧
                Tendsto (fun t => packedNeuron (θ t) k) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  obtain ⟨n,hn,f,pair,cover,H⟩ :=
    original_three_claims_all_orbits_with_pure_endpoints na δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  refine ⟨n,hn,f,pair,cover,?_⟩
  intro U B κ
  obtain ⟨p,q,hp,hq,H⟩ := H
  refine ⟨p,q,hp,hq,?_⟩
  have hκ : 0 < κ := orderAnchorKappa_pos Fintype.card_pos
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


#print axioms original_three_claims_high_probability_with_pure_endpoints
end
end MAIS.O53
