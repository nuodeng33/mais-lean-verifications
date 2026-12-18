import O53SmallCorePopulation

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- All of a finite set of persistent populations and endpoints hold on
one original trajectory and one event; no independence between the
different hit counts is assumed. -/
theorem original_concurrent_cone_populations {J : Type*} [Fintype J]
    (U : J → Set (RawTriple G)) (ho : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty)
    (nonzero : ∀ j x, x ∈ U j → 0 < ‖embedRawTriple x‖)
    (hom : ∀ j {x : RawTriple G}, x ∈ U j → ∀ a : ℝ, 0<a → a • x ∈ U j)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ p : J → ℝ, (∀ j, 0 < p j) ∧ ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
      ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) ∧
        ∀ x ∉ Bad, ∀ θ : ℝ → Fin m → Neuron G,
          θ 0 = sampleBornNeuron x → 1 < Fintype.card G →
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t) →
          (∀ T ≥ 0, (∫ s in 0..T, fullResidual (θ s)) ≤ B/τ) →
          ∀ j, ∃ I : Finset (Fin m), (m:ℝ)*p j/2 ≤ (I.card:ℝ) ∧
            ∀ i∈I, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ U j) ∧
              ∃ y ∈ U j, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y)) := by
  classical
  choose p hp proof using fun j => small_cone_population_has_endpoints (U j)
    (ho j) (hne j) (nonzero j) (hom j) B hB
  refine ⟨p,hp,fun τ m hτ hm => ?_⟩
  choose Bad bound good using fun j => proof j τ m hτ hm
  refine ⟨⋃ j, Bad j, ?_,fun x hx θ init hG flow budget j => ?_⟩
  · exact (by simpa only [tsum_fintype] using measure_iUnion_le (μ :=
        independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad
      : _ ≤ ∑ j, (independentSamples (originalIndependentGaussianTriple (G:=G)
        (standardizedVariance τ)) m) (Bad j)).trans (Finset.sum_le_sum (fun j _ => bound j))
  · exact good j x (fun h => hx (mem_iUnion.2 ⟨j,h⟩)) θ init hG flow budget

theorem total_energy_implies_physical_nonzero (p : RawTriple G)
    (hp : 0 < totalEnergy p.1 p.2.1 p.2.2) : 0 < ‖embedRawTriple p‖ := by
  apply norm_pos_iff.2
  intro e
  have E (j : Fin 3 × G) : embedRawTriple p j = 0 :=
    congrArg (fun z : JointPhysicalRaw G => z j) e
  have u : p.1 = 0 := by
    funext x
    simpa [embedRawTriple] using E (0,x)
  have v : p.2.1 = 0 := by
    funext x
    simpa [embedRawTriple] using E (1,x)
  have w : p.2.2 = 0 := by
    funext x
    simpa [embedRawTriple] using E (2,x)
  rw [u,v,w] at hp
  have Z : (WithLp.toLp 2 (fun (_ : G) => (0:ℝ))) = (0 : PhysicalWeights G) := rfl
  simp [totalEnergy,centeredTriple,centerWeight,Fin.sum_univ_three,Z] at hp

/-- The actual paper's mixed region and a selected actual purity band,
as open nonzero homogeneous cones. -/
theorem actual_mixed_band_cone_properties {I : Type*} [Finite I] (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) (ni : ∃ g, ρ i g ≠ ρ i 1) (nj : ∃ g, ρ j g ≠ ρ j 1)
    (δ₁ δ₂ : ℝ) (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let U := actualOrbitBlocks dim ρ
    let S := fun q : Bool => if q then mixedOpen U δ₂ else bandOpen (U i) δ₁ δ₂
    (∀ q, IsOpen (S q)) ∧ (∀ q, (S q).Nonempty) ∧
      (∀ q x, x ∈ S q → 0 < ‖embedRawTriple x‖) ∧
      (∀ q {x : RawTriple G}, x ∈ S q → ∀ a : ℝ, 0 < a → a • x ∈ S q) := by
  intro U S
  obtain ⟨om,nm,ob,nb⟩ :=
    actual_nontrivial_orbits_mixed_and_band_open dim ρ simple distinct distinctConj ne ni nj δ₁ δ₂ h₁ h₁₂ h₂
  refine ⟨fun q => ?_,fun q => ?_,fun q x hx => ?_,fun q x hx a ha => ?_⟩
  · cases q
    · exact ob
    · exact om
  · cases q
    · exact nb
    · exact nm
  · apply total_energy_implies_physical_nonzero
    cases q
    · exact (show x ∈ bandOpen (U i) δ₁ δ₂ from hx).1
    · exact (show x ∈ mixedOpen U δ₂ from hx).1
  · cases q
    · exact bandOpen_positive_homogeneous (U i) δ₁ δ₂ hx a ha
    · exact mixedOpen_positive_homogeneous U δ₂ hx a ha

#print axioms original_concurrent_cone_populations
#print axioms actual_mixed_band_cone_properties
end
end MAIS.O53
