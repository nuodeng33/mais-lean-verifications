import O53StandardCoreMotion

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {G : Type*} [Group G] [Fintype G]

/-- The same positive Gaussian hit-rate works at every scale; hits
persist along any trajectory that satisfies the stated physical bound. -/
theorem gaussian_motion_population (U : Set (RawTriple G)) (ho : IsOpen U)
    (hne : U.Nonempty)
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (B : ℝ) (hB : 0≤B) :
    ∃ (S : Set (RawTriple G)) (p : ℝ), IsOpen S ∧ S.Nonempty ∧ 0 < p ∧
      ∀ τ : ℝ, 0 < τ →
        (∀ x ∈ scaleTriple τ '' S, ∀ y : RawTriple G,
          ‖embedRawTriple y - embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ →
          y ∈ U) ∧
        ∀ m : ℕ, 0 < m →
          (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
            {x | coreHitCount (scaleTriple τ '' S) m x < (m:ℝ)*p/2} ≤
              ENNReal.ofReal (4 * (1-p) / ((m:ℝ)*p)) := by
  obtain ⟨S,so,sn,motion⟩ := stable_standardized_core U ho hne hom B hB
  obtain ⟨p,hp,bound⟩ := scaled_core_standard_hit_rate_has_uniform_finite_width_bound so sn
  exact ⟨S,p,so,sn,hp,fun τ hτ => ⟨motion τ hτ,bound τ hτ.ne'⟩⟩

#print axioms gaussian_motion_population
end MAIS.O53
