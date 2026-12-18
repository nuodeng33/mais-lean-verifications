import O53EarlyMarginGrowth
import O53OrderUniformEarlyGram
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The Gaussian anchor event uniformly in width and scale controls growth
of the original soft margin. At residual clock B/τ, the gain is proportional
to m τ³. Existence of that time and control of entry energy are separate. -/
theorem original_gaussian_margin_entry_by_order :
    let B := orderAnchorClock (Fintype.card G)
    let α := orderAnchorAlpha (Fintype.card G)
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
          Bad ≤ ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) ∧
        ∀ x ∉ Bad, ∀ (θ : ℝ → Fin m → Neuron G) (T : ℝ), 0 ≤ T →
          (∀ i, packedNeuron (θ 0) i = embedRawTriple (x i)) →
          (∀ i t, t ∈ Icc 0 T → HasDerivAt
            (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
          (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
          ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
          (∀ t ∈ Icc 0 T, (∫ v in 0..t, fullResidual (θ v)) ≤ B/τ) →
          (∀ t ∈ Icc 0 T, 0 < loss (θ t)) →
          (∫ v in 0..T, fullResidual (θ v)) = B/τ →
          exactSoftMargin (θ 0) +
            (3*α*B/(2*(Fintype.card G : ℝ)^5)) * ((m:ℝ)*τ^3) ≤
            exactSoftMargin (θ T) := by
  intro B α
  have hB : 0 < B := orderAnchorClock_pos _
  have hα : 0 < α := orderAnchorAlpha_pos _
  obtain ⟨p,hp,H⟩ := original_gaussian_early_gram_all_widths_by_order (G := G)
  refine ⟨p,hp,?_⟩
  intro τ m hτ hm
  obtain ⟨Bad,hBad,good⟩ := H τ m hτ hm
  refine ⟨Bad,hBad,?_⟩
  intro x hx θ T hT init flow vel Pp clk lp hit
  let n : ℝ := (Fintype.card G : ℝ)^5
  have hn : 0 < 2*n := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_pos (by norm_num) (pow_pos c _)
  let k : ℝ := 3*(m:ℝ)*α*τ^4/(2*n)
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have gram (t : ℝ) (ht : t ∈ Icc 0 T) :
      k * (fullResidual (θ t))^2 ≤ originalSpeedSq (θ t) := by
    dsimp only [k]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).mpr
    have w := good x hx θ T hT init flow vel Pp clk t ht
    dsimp only [n] at *
    convert w using 1 <;> ring
  have h := original_early_margin_growth θ 0 T k hT hk
    (fun t ht i => flow i t ht) vel lp Pp gram
  rw [hit] at h
  have eval : k*(B/τ) = (3*α*B/(2*n))*((m:ℝ)*τ^3) := by
    dsimp only [k]
    field_simp [hτ.ne',show n ≠ 0 by intro z; simp [z] at hn]
  rw [eval] at h
  exact le_sub_iff_add_le'.mp h

#print axioms original_gaussian_margin_entry_by_order
end
end MAIS.O53
