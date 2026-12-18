import O53MixedBandWitness

namespace MAIS.O53
open Set
noncomputable section

variable {G : Type*} [Group G] [Fintype G] {I : Type*}

def mixedOpen (U : I → Submodule ℝ (PhysicalWeights G)) (δ : ℝ) : Set (RawTriple G) :=
  {p | 0 < totalEnergy p.1 p.2.1 p.2.2 ∧ ∀ k, blockEnergy (U k) p.1 p.2.1 p.2.2 <
    (1-δ) * totalEnergy p.1 p.2.1 p.2.2}

def bandOpen (U : Submodule ℝ (PhysicalWeights G)) (δ₁ δ₂ : ℝ) : Set (RawTriple G) :=
  {p | 0 < totalEnergy p.1 p.2.1 p.2.2 ∧
    (1-δ₂) * totalEnergy p.1 p.2.1 p.2.2 < blockEnergy U p.1 p.2.1 p.2.2 ∧
    blockEnergy U p.1 p.2.1 p.2.2 < (1-δ₁) * totalEnergy p.1 p.2.1 p.2.2}

theorem actual_mixed_neuron_margin_is_open [Finite I]
    (U : I → Submodule ℝ (PhysicalWeights G)) (δ : ℝ) :
    IsOpen (mixedOpen U δ) := by
  have a := isOpen_lt (continuous_const : Continuous (fun _ : RawTriple G => (0:ℝ)))
    continuous_actual_total_energy
  have b : Continuous (fun p : RawTriple G => (1-δ)*totalEnergy p.1 p.2.1 p.2.2) :=
    (continuous_const : Continuous (fun _ : RawTriple G => 1-δ)).mul continuous_actual_total_energy
  have H (k : I) : IsOpen {p : RawTriple G | blockEnergy (U k) p.1 p.2.1 p.2.2 <
    (1-δ) * totalEnergy p.1 p.2.1 p.2.2} := isOpen_lt (continuous_actual_block_energy (U k)) b
  have S : mixedOpen U δ =
      {p | 0 < totalEnergy p.1 p.2.1 p.2.2} ∩
        ⋂ k, {p | blockEnergy (U k) p.1 p.2.1 p.2.2 < (1-δ)*totalEnergy p.1 p.2.1 p.2.2} := by
    ext p; simp [mixedOpen]
  rw [S]
  exact a.inter (isOpen_iInter_of_finite H)

theorem actual_purity_band_margin_is_open
    (U : Submodule ℝ (PhysicalWeights G)) (δ₁ δ₂ : ℝ) :
    IsOpen (bandOpen U δ₁ δ₂) := by
  have a := isOpen_lt (continuous_const : Continuous (fun _ : RawTriple G => (0:ℝ)))
    continuous_actual_total_energy
  have b (δ : ℝ) : Continuous (fun p : RawTriple G => (1-δ)*totalEnergy p.1 p.2.1 p.2.2) :=
    (continuous_const : Continuous (fun _ : RawTriple G => 1-δ)).mul continuous_actual_total_energy
  exact a.inter ((isOpen_lt (b δ₂) (continuous_actual_block_energy U)).inter
    (isOpen_lt (continuous_actual_block_energy U) (b δ₁)))

theorem strict_mixed_region_excludes_every_original_purity
    (U : I → Submodule ℝ (PhysicalWeights G)) (δ : ℝ)
    (p : RawTriple G) (h : p ∈ mixedOpen U δ) :
    0 < totalEnergy p.1 p.2.1 p.2.2 ∧ ∀ i, ¬ paperPure (U i) δ p.1 p.2.1 p.2.2 := by
  refine ⟨h.1,fun i hP => ?_⟩
  exact (not_lt_of_ge ((le_div_iff₀ hP.1).mp hP.2)) (h.2 i)

theorem strict_band_region_separates_original_thresholds
    (U : Submodule ℝ (PhysicalWeights G)) (δ₁ δ₂ : ℝ)
    (p : RawTriple G) (h : p ∈ bandOpen U δ₁ δ₂) :
    paperPure U δ₂ p.1 p.2.1 p.2.2 ∧ ¬ paperPure U δ₁ p.1 p.2.1 p.2.2 := by
  refine ⟨⟨h.1,(le_div_iff₀ h.1).mpr h.2.1.le⟩,?_⟩
  intro hP
  exact (not_lt_of_ge ((le_div_iff₀ hP.1).mp hP.2)) h.2.2

#print axioms actual_mixed_neuron_margin_is_open
#print axioms actual_purity_band_margin_is_open
#print axioms strict_mixed_region_excludes_every_original_purity
#print axioms strict_band_region_separates_original_thresholds
end
end MAIS.O53
