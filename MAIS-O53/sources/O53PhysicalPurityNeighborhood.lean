import O53TraceCenteredPurity

namespace MAIS.O53
open scoped BigOperators
noncomputable section

variable {G : Type*} [Group G] [Fintype G] {d : ℕ}
abbrev RawTriple (G : Type*) := (G → ℝ) × (G → ℝ) × (G → ℝ)

private theorem continuous_centerWeight : Continuous (centerWeight (G:=G)) := by
  unfold centerWeight
  refine (PiLp.continuous_toLp 2 (fun _ : G => ℝ)).comp ?_
  apply continuous_pi
  intro a
  exact (continuous_apply a).sub
    ((continuous_finsetSum _ fun b _ => continuous_apply b).div_const _)

private theorem continuous_centeredTriple_at (j : Fin 3) :
    Continuous (fun p : RawTriple G => centeredTriple p.1 p.2.1 p.2.2 j) := by
  fin_cases j
  · exact continuous_centerWeight.comp continuous_fst
  · exact continuous_centerWeight.comp (continuous_fst.comp continuous_snd)
  · exact continuous_centerWeight.comp (continuous_snd.comp continuous_snd)

theorem continuous_actual_total_energy :
    Continuous (fun p : RawTriple G => totalEnergy p.1 p.2.1 p.2.2) := by
  exact continuous_finsetSum _ fun j _ => (continuous_centeredTriple_at j).norm.pow 2

theorem continuous_actual_block_energy (U : Submodule ℝ (PhysicalWeights G)) :
    Continuous (fun p : RawTriple G => blockEnergy U p.1 p.2.1 p.2.2) := by
  exact continuous_finsetSum _ fun j _ =>
    (U.starProjection.continuous.comp (continuous_centeredTriple_at j)).norm.pow 2

def strictPurityRegion (U : Submodule ℝ (PhysicalWeights G)) (δ : ℝ) : Set (RawTriple G) :=
  {p | 0 < totalEnergy p.1 p.2.1 p.2.2 ∧
    (1 - δ) * totalEnergy p.1 p.2.1 p.2.2 < blockEnergy U p.1 p.2.1 p.2.2}

theorem original_strict_purity_is_open (U : Submodule ℝ (PhysicalWeights G)) (δ : ℝ) :
    IsOpen (strictPurityRegion U δ) := by
  have a := isOpen_lt (continuous_const : Continuous (fun _ : RawTriple G => (0:ℝ)))
    continuous_actual_total_energy
  have b : Continuous (fun p : RawTriple G => (1 - δ) * totalEnergy p.1 p.2.1 p.2.2) :=
    (continuous_const : Continuous (fun _ : RawTriple G => 1-δ)).mul continuous_actual_total_energy
  exact a.inter (isOpen_lt b (continuous_actual_block_energy U))

theorem strict_purity_region_has_original_purity (U : Submodule ℝ (PhysicalWeights G)) (δ : ℝ)
    (p : RawTriple G) (hp : p ∈ strictPurityRegion U δ) :
    paperPure U δ p.1 p.2.1 p.2.2 :=
  ⟨hp.1,(le_div_iff₀ hp.1).mpr hp.2.le⟩

theorem nondead_trace_neuron_has_actual_open_purity_neighborhood
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)] (hρ : ∃ g, ρ g ≠ ρ 1)
    (A : ℝ) (e : TraceIndex d) (δ : ℝ) (hδ : 0 < δ)
    (hn : 0 < totalEnergy (traceChannel ρ A e 0) (traceChannel ρ A e 1) (traceChannel ρ A e 2)) :
    let U := asPhysical (originalRealCoeffSpan ρ)
    let p : RawTriple G := (traceChannel ρ A e 0,traceChannel ρ A e 1,traceChannel ρ A e 2)
    ∃ ε > 0, ∀ q : RawTriple G, dist q p < ε → paperPure U δ q.1 q.2.1 q.2.2 := by
  intro U p
  have eq : blockEnergy U p.1 p.2.1 p.2.2 = totalEnergy p.1 p.2.1 p.2.2 :=
    trace_centered_block_energy_eq_total ρ hρ A e
  have hp : p ∈ strictPurityRegion U δ := by
    refine ⟨hn,?_⟩
    rw [eq]
    exact mul_lt_of_lt_one_left hn (by linarith)
  obtain ⟨ε,hε,q⟩ := Metric.isOpen_iff.mp (original_strict_purity_is_open U δ) p hp
  exact ⟨ε,hε,fun z hz => strict_purity_region_has_original_purity U δ z (q hz)⟩

#print axioms continuous_actual_total_energy
#print axioms continuous_actual_block_energy
#print axioms original_strict_purity_is_open
#print axioms nondead_trace_neuron_has_actual_open_purity_neighborhood
end
end MAIS.O53
