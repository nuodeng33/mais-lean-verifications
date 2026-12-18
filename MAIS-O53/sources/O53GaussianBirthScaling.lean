import O53GaussianBirthMoments

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G]

omit [Fintype G] in
theorem gaussian_coordinate_cubic_scaling (τ : ℝ) (a b c : G) (p : RawTriple G) :
    gaussianNeuronCoordinate a b c (scaleTriple τ p) =
      τ^3 * gaussianNeuronCoordinate a b c p := by
  simp only [gaussianNeuronCoordinate,scaleTriple,Prod.map,scaleChannel]
  ring

theorem gaussian_coordinate_variance_scaling (τ : ℝ) (a b c : G) :
    Var[gaussianNeuronCoordinate a b c; originalIndependentGaussianTriple (standardizedVariance τ)] =
    τ^6 * Var[gaussianNeuronCoordinate a b c; originalIndependentGaussianTriple 1] := by
  have hm : Measurable (scaleTriple (G:=G) τ) := by
    have H : Measurable (scaleChannel (G:=G) τ) :=
      Measurable.of_eval (fun g => measurable_const.mul (measurable_pi_apply g))
    exact H.prodMap (H.prodMap H)
  have hX : Measurable (gaussianNeuronCoordinate a b c) := by
    unfold gaussianNeuronCoordinate
    fun_prop
  rw [← independent_gaussian_triple_standardization, variance_map hX.aemeasurable hm.aemeasurable]
  have E : gaussianNeuronCoordinate a b c ∘ scaleTriple τ =
      fun p => τ^3 * gaussianNeuronCoordinate a b c p :=
    funext (gaussian_coordinate_cubic_scaling τ a b c)
  rw [E,variance_const_mul]
  ring

theorem gaussian_table_logit_variance_scaling (τ : ℝ) (m : ℕ) (a b c : G) :
    Var[actualSampleLogit m a b c; independentSamples
      (originalIndependentGaussianTriple (standardizedVariance τ)) m] =
    (m:ℝ) * τ^6 * Var[gaussianNeuronCoordinate a b c; originalIndependentGaussianTriple 1] := by
  rw [(actual_sample_logit_mean_variance (standardizedVariance τ) m a b c).2,
    gaussian_coordinate_variance_scaling]
  ring

omit [Fintype G] in
theorem gaussian_sample_logit_is_original {m : ℕ} (a b c : G) (p : Fin m → RawTriple G) :
    actualSampleLogit m a b c p =
      logit (fun i => ⟨(p i).1,(p i).2.1,(p i).2.2⟩) a b c := rfl

#print axioms gaussian_coordinate_variance_scaling
#print axioms gaussian_table_logit_variance_scaling
#print axioms gaussian_sample_logit_is_original
end
end MAIS.O53
