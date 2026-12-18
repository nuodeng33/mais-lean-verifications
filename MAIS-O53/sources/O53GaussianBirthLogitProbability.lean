import O53GaussianBirthScaling

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G]

theorem actual_sample_logit_memLp (v : ℝ≥0) (m : ℕ) (a b c : G) :
    MemLp (actualSampleLogit m a b c) 2
      (independentSamples (originalIndependentGaussianTriple v) m) := by
  let μ := originalIndependentGaussianTriple (G:=G) v
  let : IsProbabilityMeasure μ := by dsimp [μ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  have K (j : Fin m) : MemLp (fun p : Fin m → RawTriple G => gaussianNeuronCoordinate a b c (p j))
      2 (independentSamples μ m) :=
    (actual_gaussian_neuron_coordinate_memLp v a b c).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m => μ) j)
  unfold actualSampleLogit
  exact memLp_finsetSum Finset.univ (fun j _ => K j)

theorem gaussian_logit_bad_probability (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (m : ℕ) (hm : 0 < m) (a b c : G) :
    let μ := independentSamples (originalIndependentGaussianTriple (standardizedVariance τ)) m
    μ {p | ε*(m:ℝ)*τ^3 < |actualSampleLogit m a b c p|} ≤
      ENNReal.ofReal (Var[gaussianNeuronCoordinate a b c; originalIndependentGaussianTriple 1] /
        ((m:ℝ)*ε^2)) := by
  intro μ
  let v := standardizedVariance τ
  let γ := originalIndependentGaussianTriple (G:=G) v
  let : IsProbabilityMeasure γ := by dsimp [γ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  let : IsProbabilityMeasure μ := by dsimp [μ, independentSamples]; change IsProbabilityMeasure (Measure.pi (fun _ : Fin m => γ)); infer_instance
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < ε*(m:ℝ)*τ^3 := by positivity
  have B := meas_ge_le_variance_div_sq (actual_sample_logit_memLp v m a b c) hp
  have Z := (actual_sample_logit_mean_variance v m a b c).1
  change μ {p | ε*(m:ℝ)*τ^3 ≤
    |actualSampleLogit m a b c p - ∫ x, actualSampleLogit m a b c x ∂μ|} ≤ _ at B
  change (∫ x, actualSampleLogit m a b c x ∂μ)=0 at Z
  rw [Z] at B
  simp only [sub_zero] at B
  have V := gaussian_table_logit_variance_scaling τ m a b c
  change Var[actualSampleLogit m a b c; μ]=_ at V
  change _ ≤ ENNReal.ofReal (Var[actualSampleLogit m a b c; μ] / _) at B
  rw [V] at B
  have sub : {p | ε*(m:ℝ)*τ^3 < |actualSampleLogit m a b c p|} ⊆
      {p | ε*(m:ℝ)*τ^3 ≤ |actualSampleLogit m a b c p|} := by
    intro p hp'
    simpa only [Set.mem_ofPred_eq] using (le_of_lt (Set.mem_ofPred_eq.mp hp'))
  exact (measure_mono sub).trans (B.trans_eq (by
    congr 1
    field_simp
    ) )

theorem gaussian_table_bad_probability (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    μ {p | ∃ a b c : G, ε*(m:ℝ)*τ^3 <
      |logit (fun i => ⟨(p i).1,(p i).2.1,(p i).2.2⟩) a b c|} ≤
      ∑ z : G × G × G, ENNReal.ofReal
        (Var[gaussianNeuronCoordinate z.1 z.2.1 z.2.2; originalIndependentGaussianTriple 1] /
          ((m:ℝ)*ε^2)) := by
  intro μ
  let A (z : G × G × G) := {p | ε*(m:ℝ)*τ^3 < |actualSampleLogit m z.1 z.2.1 z.2.2 p|}
  calc
    _ ≤ μ (⋃ z, A z) := by
      apply measure_mono
      rintro p ⟨a,b,c,h⟩
      exact Set.mem_iUnion.mpr ⟨(a,b,c),by simpa [A,gaussian_sample_logit_is_original] using h⟩
    _ ≤ ∑ z, μ (A z) := by simpa only [tsum_fintype] using measure_iUnion_le (μ:=μ) A
    _ ≤ _ := Finset.sum_le_sum (fun z _ => gaussian_logit_bad_probability τ ε hτ hε m hm z.1 z.2.1 z.2.2)

#print axioms gaussian_table_bad_probability
#print axioms gaussian_logit_bad_probability
end
end MAIS.O53
