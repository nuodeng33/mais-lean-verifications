import O53OriginalHighProbability
import O53OrderUniformConditionalBudget
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators ProbabilityTheory
namespace MAIS.O53
noncomputable section
set_option maxHeartbeats 600000
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem orderAnchorKappa_pos {n : ℕ} (h : 0 < n) : 0 < orderAnchorKappa n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have hB := orderAnchorClock_pos n
  have hα := orderAnchorAlpha_pos n
  unfold orderAnchorKappa
  positivity

def orderResidualConstant (n : ℕ) : ℝ :=
  5*orderAnchorClock n + 2*(6*(n:ℝ))/(3*orderAnchorKappa n)

theorem orderResidualConstant_pos {n : ℕ} (h : 0 < n) :
    0 < orderResidualConstant n := by
  unfold orderResidualConstant
  have hB := orderAnchorClock_pos n
  have hκ := orderAnchorKappa_pos h
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  positivity

theorem original_gaussian_finite_training_budget_by_order :
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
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
  intro B κ
  have κp : 0 < κ := orderAnchorKappa_pos Fintype.card_pos
  let K := 6*(Fintype.card G : ℝ)
  obtain ⟨p,pP,H⟩ := original_gaussian_conditional_residual_budget_by_order (G:=G) K
  refine ⟨p,pP,?_⟩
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

theorem original_gaussian_global_training_budget_by_order :
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m → 1 < Fintype.card G →
        let M := κ*(m:ℝ)*τ^3/2
        Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
        2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ M →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
          termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) ∧
          (∀ T ≥ 0, (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          (∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))) ≤
            ENNReal.ofReal ((5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) := by
  intro B κ
  obtain ⟨p,hp,H⟩ := original_gaussian_finite_training_budget_by_order (G:=G)
  refine ⟨p,hp,?_⟩
  intro τ m hτ hm hg M b1 b2
  obtain ⟨Bad,hBad,good⟩ := H τ m hτ hm hg b1 b2
  let Zero := {x : Fin m → RawTriple G | packFlat (sampleBornNeuron x) = 0}
  refine ⟨Bad ∪ Zero,?_,?_⟩
  · exact (measure_union_le Bad Zero).trans (by simpa [Zero,gaussian_flat_zero_null τ hτ m hm] using hBad)
  intro x hx
  have hnx : packFlat (sampleBornNeuron x) ≠ 0 := fun e => hx (Or.inr e)
  obtain ⟨z,h0,hd⟩ := original_flat_global_flow_at (packFlat (sampleBornNeuron x)) hg
  let θ := fun t => flatNeuron (z t)
  have init : θ 0 = sampleBornNeuron x := by simp [θ,h0,flat_neuron_roundtrip]
  have flow (t : ℝ) (ht : 0 ≤ t) (i : Fin m) : HasDerivAt
      (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t := by
    have D := (flatBlock i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    rw [show (⇑(flatBlock i) ∘ z) = (fun v => packedNeuron (θ v) i) from
      funext (fun v => flat_block_eq (z v) i),flat_block_velocity] at D
    exact D
  refine ⟨θ,init,flow,?_⟩
  have bound (T : ℝ) (hT : 0 ≤ T) :
      (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ := by
    have cz : ContinuousOn z (Icc 0 T) := HasDerivAt.continuousOn (fun t ht => hd t ht.1)
    have vel (i : Fin m) : ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T) := by
      simp only [θ,← flat_block_velocity]
      exact (flatBlock i).continuous.comp_continuousOn (original_flat_velocity_contDiff.continuous.comp_continuousOn cz)
    exact good x (fun hx' => hx (Or.inl hx')) θ T hT
      (fun i => by rw [init]; rfl)
      (fun i t ht => flow t ht.1 i) vel
      (original_flat_residual_continuous.comp_continuousOn cz)
      (original_flat_margin_mass_continuous.comp_continuousOn cz)
      (fun t _ => (original_loss_and_residual_positive (θ t) hg).1)
      (fun t ht => original_flow_radius_pos_of_flat_ne_zero (z t)
        (original_flat_flow_ne_zero z hd (h0.symm ▸ hnx) t ht.1))
  refine ⟨bound,training_lintegral_of_uniform_cutoffs _ _ ?_ ?_ bound⟩
  · exact original_flat_residual_continuous.comp_continuousOn
      (HasDerivAt.continuousOn (fun t ht => hd t ht))
  · exact fun t _ => (original_loss_and_residual_positive (θ t) hg).2.le

theorem original_gaussian_training_with_persistent_populations_by_order {J : Type*} [Fintype J]
    (U : J → Set (RawTriple G)) (ho : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty)
    (nonzero : ∀ j x, x ∈ U j → 0 < ‖embedRawTriple x‖)
    (hom : ∀ j {x : RawTriple G}, x ∈ U j → ∀ a : ℝ, 0 < a → a • x ∈ U j)
    :
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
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
  intro B κ
  obtain ⟨p,hp,H⟩ := original_gaussian_global_training_budget_by_order (G:=G)
  have hB : 0 < B := orderAnchorClock_pos _
  have hκ : 0 < κ := orderAnchorKappa_pos Fintype.card_pos
  let D := 5*B+2*(6*(Fintype.card G : ℝ))/(3*κ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨q,hq,K⟩ := original_concurrent_cone_populations U ho hne nonzero hom D hD
  refine ⟨p,q,hp,hq,?_⟩
  intro τ m hτ hm hg M e₁ e₂
  obtain ⟨A,hA,hGood⟩ := H τ m hτ hm hg e₁ e₂
  obtain ⟨C,hC,hPop⟩ := K τ m hτ hm
  refine ⟨A ∪ C, (measure_union_le A C).trans (add_le_add hA hC),?_⟩
  intro x hx
  obtain ⟨θ,ini,ode,finite,inf⟩ := hGood x (fun a => hx (Or.inl a))
  exact ⟨θ,ini,ode,finite,inf,hPop x (fun c => hx (Or.inr c)) θ ini hg ode finite⟩

theorem original_three_claims_for_orbit_family_by_order {I : Type*} [Fintype I] [Nontrivial I]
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
            ∀ k ∈ S, ∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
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
    refine ⟨S,pS,fun k hk t ht => ?_⟩
    exact (strict_band_region_separates_original_thresholds (U i) (δ/2) δ _ ((hs k hk).1 t ht)).1
  · intro i t ht
    obtain ⟨S,pS,hs⟩ := pop (some (.inr i))
    exact original_band_fraction_gap (U i) δ₁ δ₂ h₁₂.le hm (θ t) S (q (some (.inr i))) pS
      (fun k hk => (hs k hk).1 t ht)

theorem original_three_claims_all_orbits_by_order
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
            ∀ k ∈ S, ∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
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
  obtain ⟨p,q,hp,hq,H⟩ := original_three_claims_for_orbit_family_by_order
    (fun i => (f i).dim) (fun i => (f i).rep) (fun i => (f i).simple)
    (fun i j ne => (d i j ne).1) (fun i j ne => (d i j ne).2) (fun i => (f i).nt)
    δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  exact ⟨p,q,hp,hq,
    fun τ m hτ hm => H τ m hτ hm (by omega)⟩

theorem original_three_claims_high_probability_by_order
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
            ∀ k ∈ S, ∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  obtain ⟨n,hn,f,pair,cover,H⟩ :=
    original_three_claims_all_orbits_by_order na δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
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

#print axioms original_gaussian_global_training_budget_by_order
#print axioms original_three_claims_high_probability_by_order
end
end MAIS.O53
