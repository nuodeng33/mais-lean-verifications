import O53PureGaussianRoom

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
variable {G : Type*} [Fintype G]

def standardizedVariance (τ : ℝ) : ℝ≥0 := NNReal.mk (τ^2) (sq_nonneg τ)
def scaleChannel (τ : ℝ) (u : G → ℝ) : G → ℝ := fun g => τ*u g
def scaleTriple (τ : ℝ) : RawTriple G → RawTriple G :=
  Prod.map (scaleChannel τ) (Prod.map (scaleChannel τ) (scaleChannel τ))

private theorem measurable_scaleChannel (τ : ℝ) : Measurable (scaleChannel (G:=G) τ) :=
  Measurable.of_eval (fun g => measurable_const.mul (measurable_pi_apply g))

theorem independent_gaussian_channel_standardization (τ : ℝ) :
    (gaussianChannel (G:=G) 1).map (scaleChannel τ) = gaussianChannel (standardizedVariance τ) := by
  unfold gaussianChannel scaleChannel
  have K : Measurable (fun x : ℝ => τ*x) := measurable_const.mul measurable_id
  rw [Measure.pi_map_pi (f:=fun _ : G => fun x : ℝ => τ*x) (fun _ => K.aemeasurable)]
  congr 1
  funext g
  simpa [standardizedVariance] using (gaussianReal_map_const_mul (μ:=0) (v:=1) τ)

theorem independent_gaussian_triple_standardization (τ : ℝ) :
    (originalIndependentGaussianTriple (G:=G) 1).map (scaleTriple τ) =
      originalIndependentGaussianTriple (standardizedVariance τ) := by
  let μ := gaussianChannel (G:=G) 1
  let f := scaleChannel (G:=G) τ
  have mf : Measurable f := measurable_scaleChannel τ
  letI : IsProbabilityMeasure μ := by unfold μ gaussianChannel; infer_instance
  letI : IsProbabilityMeasure (μ.prod μ) := by infer_instance
  unfold originalIndependentGaussianTriple scaleTriple
  change (μ.prod (μ.prod μ)).map (Prod.map f (Prod.map f f)) = _
  rw [← Measure.map_prod_map μ (μ.prod μ) mf (mf.prodMap mf),
    ← Measure.map_prod_map μ μ mf mf]
  simp only [μ,f,independent_gaussian_channel_standardization]

theorem scaled_core_hit_probability_is_exactly_standard (τ : ℝ) (hτ : τ ≠ 0)
    (S : Set (RawTriple G)) (hS : MeasurableSet (scaleTriple τ '' S)) :
    originalIndependentGaussianTriple (standardizedVariance τ) (scaleTriple τ '' S) =
      originalIndependentGaussianTriple 1 S := by
  rw [← independent_gaussian_triple_standardization τ]
  have mf := measurable_scaleChannel (G:=G) τ
  have M : Measurable (scaleTriple (G:=G) τ) := mf.prodMap (mf.prodMap mf)
  rw [Measure.map_apply M hS]
  have ci : Function.Injective (scaleChannel (G:=G) τ) := by
    intro a b h
    funext x
    exact mul_left_cancel₀ hτ (congrFun h x)
  have inj : Function.Injective (scaleTriple (G:=G) τ) := ci.prodMap (ci.prodMap ci)
  rw [Set.preimage_image_eq _ inj]

private theorem scale_inverse (τ : ℝ) (hτ : τ ≠ 0) (p : RawTriple G) :
    scaleTriple τ⁻¹ (scaleTriple τ p) = p := by
  rcases p with ⟨u,v,w⟩
  have scalar (a : ℝ) : τ⁻¹ * (τ*a) = a := by rw [← mul_assoc,inv_mul_cancel₀ hτ,one_mul]
  have H (f : G → ℝ) : scaleChannel τ⁻¹ (scaleChannel τ f) = f := by
    funext g
    exact scalar (f g)
  simp only [scaleTriple,Prod.map,H]

theorem scaled_gaussian_core_probability_for_any_measurable_core
    (τ : ℝ) (hτ : τ ≠ 0) (S : Set (RawTriple G)) (hS : MeasurableSet S) :
    originalIndependentGaussianTriple (standardizedVariance τ) (scaleTriple τ '' S) =
      originalIndependentGaussianTriple 1 S := by
  apply scaled_core_hit_probability_is_exactly_standard τ hτ S
  have im : scaleTriple τ '' S = (scaleTriple τ⁻¹) ⁻¹' S := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      simpa only [Set.mem_preimage,scale_inverse τ hτ] using hb
    · intro ha
      refine ⟨scaleTriple τ⁻¹ a,ha,?_⟩
      simpa only [inv_inv] using scale_inverse τ⁻¹ (inv_ne_zero hτ) a
  rw [im]
  have f := measurable_scaleChannel (G:=G) τ⁻¹
  exact hS.preimage (f.prodMap (f.prodMap f))

#print axioms scaled_gaussian_core_probability_for_any_measurable_core
#print axioms independent_gaussian_triple_standardization
#print axioms scaled_core_hit_probability_is_exactly_standard
end
end MAIS.O53
