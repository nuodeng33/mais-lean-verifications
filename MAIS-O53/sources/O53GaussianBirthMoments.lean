import O53GaussianConditionalBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

private def readTriple (a b c : G) (p : RawTriple G) : ℝ × ℝ × ℝ :=
  (p.1 a,p.2.1 b,p.2.2 c)

omit [Group G] [Fintype G] in
private theorem measurable_readTriple (a b c : G) : Measurable (readTriple a b c) := by
  unfold readTriple
  exact ((measurable_pi_apply a).comp measurable_fst).prodMk
    (((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply c).comp (measurable_snd.comp measurable_snd)))

omit [Group G] in
theorem gaussian_actual_coordinate_triple (v : ℝ≥0) (a b c : G) :
    (originalIndependentGaussianTriple v).map (readTriple a b c) =
      (gaussianReal 0 v).prod ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let μ := gaussianChannel (G:=G) v
  let γ := gaussianReal 0 v
  let : IsProbabilityMeasure μ := by unfold μ gaussianChannel; infer_instance
  let : IsProbabilityMeasure (μ.prod μ) := by infer_instance
  have E (i : G) : μ.map (Function.eval i) = γ :=
    (measurePreserving_eval (μ:=fun _ : G => γ) i).map_eq
  change (μ.prod (μ.prod μ)).map (Prod.map (Function.eval a)
    (Prod.map (Function.eval b) (Function.eval c))) = _
  rw [← Measure.map_prod_map μ (μ.prod μ) (measurable_pi_apply a)
      ((measurable_pi_apply b).prodMap (measurable_pi_apply c)),
    ← Measure.map_prod_map μ μ (measurable_pi_apply b) (measurable_pi_apply c),E,E,E]

def gaussianNeuronCoordinate (a b c : G) (p : RawTriple G) : ℝ :=
  (p.1 a+p.2.1 b)^2*p.2.2 c

omit [Group G] in
theorem actual_gaussian_neuron_coordinate_centered (v : ℝ≥0) (a b c : G) :
    (∫ p, gaussianNeuronCoordinate a b c p ∂originalIndependentGaussianTriple v) = 0 := by
  let γ := gaussianReal 0 v
  let f := fun q : ℝ × ℝ × ℝ => (q.1+q.2.1)^2*q.2.2
  change (∫ p, f (readTriple a b c p) ∂originalIndependentGaussianTriple v) = _
  rw [← integral_map (measurable_readTriple a b c).aemeasurable
    (show Measurable f from by dsimp [f]; fun_prop).aestronglyMeasurable,
    gaussian_actual_coordinate_triple]
  change (∫ q, f q ∂γ.prod (γ.prod γ)) = _
  let J := measurePreserving_prodAssoc γ γ γ
  rw [← J.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding]
  change (∫ z : (ℝ × ℝ) × ℝ, (z.1.1+z.1.2)^2*z.2 ∂(γ.prod γ).prod γ) = _
  rw [integral_prod_mul (fun z : ℝ × ℝ => (z.1+z.2)^2) (fun z : ℝ => z)]
  simp [γ]

omit [Group G] in
theorem actual_gaussian_neuron_coordinate_memLp (v : ℝ≥0) (a b c : G) :
    MemLp (gaussianNeuronCoordinate a b c) 2 (originalIndependentGaussianTriple v) := by
  let γ := gaussianReal 0 v
  let f := fun q : ℝ × ℝ × ℝ => (q.1+q.2.1)^2*q.2.2
  have fm : Measurable f := by dsimp [f]; fun_prop
  change MemLp (f ∘ readTriple a b c) _ _
  rw [← memLp_map_measure_iff fm.aestronglyMeasurable (measurable_readTriple a b c).aemeasurable,
    gaussian_actual_coordinate_triple]
  change MemLp f 2 (γ.prod (γ.prod γ))
  let J := measurePreserving_prodAssoc γ γ γ
  rw [← J.map_eq,MeasurableEquiv.memLp_map_measure_iff]
  change MemLp (fun z : (ℝ × ℝ) × ℝ => (z.1.1+z.1.2)^2*z.2) 2 ((γ.prod γ).prod γ)
  have lp4 : MemLp (fun x : ℝ => x) 4 γ := memLp_id_gaussianReal' _ (by norm_num)
  have lp2 : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal' _ (by norm_num)
  have zint : Integrable (fun z : ℝ × ℝ => (z.1+z.2)^4) (γ.prod γ) := by
    have p4 := ((lp4.comp_fst γ).add (lp4.comp_snd γ)).integrable_norm_pow (p:=4) (by decide)
    simpa only [Real.norm_eq_abs,Pi.add_apply,(Even.pow_abs (by decide : Even (4 : ℕ)))] using p4
  have wint := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp lp2
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have h := zint.mul_prod wint
  convert h using 1
  ext z
  simp only [id_eq]
  ring

def actualSampleLogit (m : ℕ) (a b c : G) (p : Fin m → RawTriple G) : ℝ :=
  ∑ i, gaussianNeuronCoordinate a b c (p i)

omit [Group G] in
theorem actual_sample_logit_mean_variance (v : ℝ≥0) (m : ℕ) (a b c : G) :
    let μ := originalIndependentGaussianTriple v
    let ν := independentSamples μ m
    (∫ p, actualSampleLogit m a b c p ∂ν) = 0 ∧
      Var[actualSampleLogit m a b c; ν] =
        (m:ℝ)*Var[gaussianNeuronCoordinate a b c; μ] := by
  intro μ ν
  let f := gaussianNeuronCoordinate a b c
  let : IsProbabilityMeasure μ := by dsimp [μ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  let : IsProbabilityMeasure ν := by dsimp [ν,independentSamples]; infer_instance
  have F : MemLp f 2 μ := actual_gaussian_neuron_coordinate_memLp v a b c
  have V (i : Fin m) : MemLp (fun p : Fin m → RawTriple G => f (p i)) 2 ν :=
    F.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)
  constructor
  · unfold actualSampleLogit
    rw [integral_finsetSum _ (fun i _ => (V i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_comp_eval (μ:=fun _ : Fin m => μ) (i:=i) F.aestronglyMeasurable]
    exact actual_gaussian_neuron_coordinate_centered v a b c
  · have p : actualSampleLogit m a b c = ∑ i : Fin m, fun ω => f (ω i) := by
      funext p
      simp [actualSampleLogit,Finset.sum_apply,f]
    rw [p,variance_sum_pi (μ:=fun _ : Fin m => μ) (fun _ => F)]
    simp [f]

#print axioms actual_sample_logit_mean_variance
#print axioms gaussian_actual_coordinate_triple
#print axioms actual_gaussian_neuron_coordinate_centered
#print axioms actual_gaussian_neuron_coordinate_memLp
end
end MAIS.O53
