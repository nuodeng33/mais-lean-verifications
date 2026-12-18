import O53ProductHitCounting

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

private theorem scaled_core_measurable (τ : ℝ) (hτ : τ ≠ 0)
    {S : Set (RawTriple G)} (hS : MeasurableSet S) :
    MeasurableSet (scaleTriple τ '' S) := by
  let f : RawTriple G → RawTriple G := scaleTriple τ
  let e : RawTriple G → RawTriple G := scaleTriple τ⁻¹
  have undo (a : RawTriple G) : e (f a) = a := by
    rcases a with ⟨u,v,w⟩
    have H (k : G → ℝ) : scaleChannel τ⁻¹ (scaleChannel τ k) = k := by
      funext i
      change τ⁻¹ * (τ * k i) = k i
      rw [← mul_assoc,inv_mul_cancel₀ hτ,one_mul]
    simp only [e,f,scaleTriple,Prod.map,H]
  have redo (a : RawTriple G) : f (e a) = a := by
    rcases a with ⟨u,v,w⟩
    have H (k : G → ℝ) : scaleChannel τ (scaleChannel τ⁻¹ k) = k := by
      funext i
      change τ * (τ⁻¹ * k i) = k i
      rw [← mul_assoc,mul_inv_cancel₀ hτ,one_mul]
    simp only [e,f,scaleTriple,Prod.map,H]
  change MeasurableSet (f '' S)
  have eq : f '' S = e ⁻¹' S := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      simpa only [Set.mem_preimage,undo] using hb
    · intro h
      exact ⟨e a,h,redo a⟩
  rw [eq]
  have mf : Measurable (scaleChannel (G:=G) τ⁻¹) :=
    Measurable.of_eval (fun i => measurable_const.mul (measurable_pi_apply i))
  exact hS.preimage (mf.prodMap (mf.prodMap mf))

private theorem gaussian_triple_prob (v : ℝ≥0) :
    IsProbabilityMeasure (originalIndependentGaussianTriple (G:=G) v) := by
  unfold originalIndependentGaussianTriple gaussianChannel
  infer_instance

theorem scaled_core_standard_hit_rate_has_uniform_finite_width_bound
    {S : Set (RawTriple G)} (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ p : ℝ, 0 < p ∧ ∀ (τ : ℝ), τ ≠ 0 → ∀ (m : ℕ), 0 < m →
      (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
        {x | coreHitCount (scaleTriple τ '' S) m x < (m:ℝ)*p/2} ≤
          ENNReal.ofReal (4 * (1-p) / ((m:ℝ)*p)) := by
  let μ := originalIndependentGaussianTriple (G:=G) 1
  letI := original_independent_gaussian_triple_open_positive (G:=G) 1 (by norm_num)
  letI : IsProbabilityMeasure μ := gaussian_triple_prob 1
  have h : 0 < μ S := IsOpen.measure_pos μ hS hne
  let p := μ.real S
  have hp : 0 < p := ENNReal.toReal_pos h.ne' (measure_ne_top μ S)
  refine ⟨p,hp,?_⟩
  intro τ hτ m hm
  let v := standardizedVariance τ
  let ν := originalIndependentGaussianTriple (G:=G) v
  letI : IsProbabilityMeasure ν := gaussian_triple_prob v
  let T := scaleTriple τ '' S
  have mT : MeasurableSet T := scaled_core_measurable τ hτ hS.measurableSet
  have eq : ν.real T = p := congrArg ENNReal.toReal
    (scaled_gaussian_core_probability_for_any_measurable_core τ hτ S hS.measurableSet)
  have B := independent_core_count_shortfall_bound ν mT m hm (eq.symm ▸ hp)
  rwa [eq] at B

#print axioms scaled_core_standard_hit_rate_has_uniform_finite_width_bound
end
end MAIS.O53
