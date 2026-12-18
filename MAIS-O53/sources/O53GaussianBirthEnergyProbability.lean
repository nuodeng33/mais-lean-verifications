import O53GaussianBirthEnergy

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G]

theorem born_energy_variance_scaling (τ : ℝ) :
    Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple (standardizedVariance τ)] =
      τ^4 * Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple 1] := by
  have hm : Measurable (scaleTriple (G:=G) τ) := by
    have H : Measurable (scaleChannel (G:=G) τ) :=
      Measurable.of_eval (fun g => measurable_const.mul (measurable_pi_apply g))
    exact H.prodMap (H.prodMap H)
  have hX : Measurable (bornNeuronEnergy (G:=G)) := by
    simp_rw [show bornNeuronEnergy (G:=G)=fun p => ∑ k, (bornEnergyCoordinate k p)^2
      from funext born_neuron_energy_is_coordinate_sum]
    apply Finset.measurable_sum
    intro k _
    exact (gaussian_born_coordinate_preserving 1 k).measurable.pow_const 2
  rw [← independent_gaussian_triple_standardization,variance_map hX.aemeasurable hm.aemeasurable]
  have E : bornNeuronEnergy (G:=G) ∘ scaleTriple τ = fun p => τ^2*bornNeuronEnergy p := by
    funext p
    have embed : embedRawTriple (scaleTriple τ p) = τ • embedRawTriple p := by
      ext j
      rcases j with ⟨k,i⟩
      fin_cases k <;> rfl
    change ‖embedRawTriple (scaleTriple τ p)‖^2 = τ^2*‖embedRawTriple p‖^2
    rw [embed,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [E,variance_const_mul]
  ring

theorem born_total_energy_moments (τ : ℝ) (m : ℕ) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    let F := fun p : Fin m → RawTriple G => ∑ i, bornNeuronEnergy (p i)
    MemLp F 2 μ ∧
      (∫ p, F p ∂μ) = 3*(Fintype.card G : ℝ)*(m:ℝ)*τ^2 ∧
      Var[F; μ] = (m:ℝ)*τ^4*Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple 1] := by
  intro μ F
  let v := standardizedVariance τ
  let γ := originalIndependentGaussianTriple (G:=G) v
  let : IsProbabilityMeasure γ := by dsimp [γ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin m => γ))
    infer_instance
  obtain ⟨L,E⟩ := gaussian_born_neuron_energy_moments (G:=G) v
  have V (i : Fin m) : MemLp (fun p : Fin m → RawTriple G => bornNeuronEnergy (p i)) 2 μ :=
    L.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => γ) i)
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => V i),?_,?_⟩
  · dsimp only [F]
    rw [integral_finsetSum _ (fun i _ => (V i).integrable (by norm_num))]
    have I (i : Fin m) : (∫ p : Fin m → RawTriple G, bornNeuronEnergy (p i) ∂μ) =
        3*(Fintype.card G : ℝ)*(v:ℝ) := by
      change (∫ p, bornNeuronEnergy (p i) ∂Measure.pi (fun _ : Fin m => γ)) = _
      rw [integral_comp_eval (μ:=fun _ : Fin m => γ) (i:=i) L.aestronglyMeasurable]
      exact E
    simp only [I,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,v,standardizedVariance,NNReal.coe_mk]
    ring
  · have Eq : F = ∑ i : Fin m, fun p => bornNeuronEnergy (p i) :=
      funext (fun p => by simp [F,Finset.sum_apply])
    rw [Eq,variance_sum_pi (μ:=fun _ : Fin m => γ) (fun _ => L)]
    simp [γ,v,born_energy_variance_scaling,nsmul_eq_mul,mul_assoc]

theorem born_total_energy_is_original [DecidableEq G] {m : ℕ} (p : Fin m → RawTriple G) :
    originalNormSq (sampleBornNeuron p) = ∑ i, bornNeuronEnergy (p i) := rfl

theorem gaussian_born_total_energy_bad [DecidableEq G] (τ : ℝ) (hτ : 0<τ) (m : ℕ) (hm : 0<m)
    (hn : 0<Fintype.card G) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    μ {p | 6*(Fintype.card G : ℝ)*(m:ℝ)*τ^2 < originalNormSq (sampleBornNeuron p)} ≤
      ENNReal.ofReal (Var[bornNeuronEnergy (G:=G); originalIndependentGaussianTriple 1] /
        ((m:ℝ)*(3*(Fintype.card G : ℝ))^2)) := by
  intro μ
  let g (p : Fin m → RawTriple G) := ∑ i, bornNeuronEnergy (p i)
  let e := 3*(Fintype.card G : ℝ)*(m:ℝ)*τ^2
  let γ := originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)
  let : IsProbabilityMeasure γ := by dsimp [γ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin m => γ))
    infer_instance
  have npos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast hn
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have ep : 0 < e := by dsimp [e]; positivity
  obtain ⟨L,E,V⟩ := born_total_energy_moments (G:=G) τ m
  have H := meas_ge_le_variance_div_sq L ep
  change μ {p | e ≤ |g p - ∫ x, g x ∂μ|} ≤ _ at H
  change (∫ x, g x ∂μ)=e at E
  rw [E] at H
  have sub : {p | 6*(Fintype.card G : ℝ)*(m:ℝ)*τ^2 < originalNormSq (sampleBornNeuron p)} ⊆
      {p | e ≤ |g p-e|} := by
    intro p hp
    change 6*(Fintype.card G : ℝ)*(m:ℝ)*τ^2 < originalNormSq (sampleBornNeuron p) at hp
    rw [born_total_energy_is_original] at hp
    change e ≤ |g p-e|
    have hi : 2*e < g p := by dsimp only [e,g]; nlinarith only [hp]
    exact (show e ≤ g p-e by linarith).trans (le_abs_self _)
  refine (measure_mono sub).trans (H.trans_eq ?_)
  change Var[g; μ] = _ at V
  change ENNReal.ofReal (Var[g; μ]/e^2) = _
  rw [V]
  congr 1
  dsimp only [e]
  field_simp

#print axioms born_energy_variance_scaling
#print axioms born_total_energy_moments
#print axioms gaussian_born_total_energy_bad
end
end MAIS.O53
