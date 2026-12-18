import O53OriginalUniformFinal

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def OriginalTrajectory {m : ℕ} (θ : ℝ → Fin m → Neuron G) : Prop :=
  ∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t

def originalTotalResidual {m : ℕ} (θ : ℝ → Fin m → Neuron G) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))

def OriginalSuccessfulLimits {m : ℕ} (θ : ℝ → Fin m → Neuron G) : Prop :=
  Tendsto (fun t => loss (θ t)) atTop (𝓝 0) ∧
  (∀ a b c : G, c ≠ a*b →
    Tendsto (fun t => logit (θ t) a b (a*b)-logit (θ t) a b c) atTop atTop) ∧
  Tendsto (fun t => originalRadius (θ t)) atTop atTop

/-- PDF theorem 3.1, second part: no good-event restriction. -/
theorem original_limits_of_finite_total_residual {m : ℕ}
    (θ : ℝ → Fin m → Neuron G) (hG : 1 < Fintype.card G)
    (flow : OriginalTrajectory θ) (hfinite : originalTotalResidual θ < ⊤) :
    OriginalSuccessfulLimits θ := by
  let M := originalTotalResidual θ
  have hfinite' : M ≠ ⊤ := hfinite.ne
  have cont (T : ℝ) : ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) := by
    have dz (t : ℝ) (ht : t ∈ Icc 0 T) :=
      flat_derivative_of_blocks θ t (flow t ht.1)
    simpa [Function.comp_def,flat_neuron_roundtrip] using
      (original_flat_residual_continuous (G:=G) (m:=m)).comp_continuousOn
        (HasDerivAt.continuousOn dz)
  have fin (T : ℝ) (hT : 0 ≤ T) :
      (∫ t in 0..T, fullResidual (θ t)) ≤ M.toReal := by
    have fi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      ((cont T).intervalIntegrable_of_Icc (μ:=volume) hT)
    have nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] fun t => fullResidual (θ t) :=
      Filter.Eventually.of_forall (fun t => (original_loss_and_residual_positive (θ t) hG).2.le)
    rw [intervalIntegral.integral_of_le hT]
    have hh : ENNReal.ofReal (∫ t in Ioc 0 T, fullResidual (θ t)) ≤ M := by
      rw [ofReal_integral_eq_lintegral_ofReal fi nn]
      exact lintegral_mono_set (fun t ht => ht.1)
    rw [← ENNReal.ofReal_toReal hfinite'] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hh
  have L := original_loss_tendsto_zero_of_finite_budget θ hG M.toReal flow fin
  exact ⟨L,original_margins_tendsto_top_of_loss_zero θ hG L,
    original_radius_tendsto_top_of_loss_zero θ hG L⟩

/-- PDF theorem 3.1, high-probability assertion, including abelian
groups of order at least two. No purity data enter this proof. -/
theorem original_training_high_probability_every_group
    (hG : 1 < Fintype.card G) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∃ Bad : Set (Fin m → RawTriple G), MeasurableSet Bad ∧
        (independentSamples (originalIndependentGaussianTriple (G:=G)
          (standardizedVariance τ)) m) Bad ≤ ε m ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          OriginalTrajectory θ ∧
          originalTotalResidual θ ≤ ENNReal.ofReal (orderResidualConstant (Fintype.card G)/τ) ∧
          OriginalSuccessfulLimits θ := by
  obtain ⟨p,hp,H⟩ := original_gaussian_global_training_budget_by_order (G:=G)
  let κ := orderAnchorKappa (Fintype.card G)
  have hκ : 0 < κ := orderAnchorKappa_pos Fintype.card_pos
  let ε (m : ℕ) := (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
    termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m
  refine ⟨ε,original_training_budget_failure_tends_to_zero κ hκ p hp,?_⟩
  have width_top : Tendsto (fun m : ℕ => κ*(m:ℝ)*τ^3/2) atTop atTop := by
    have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
      (show 0<κ*τ^3/2 by positivity)
    apply t.congr
    intro m
    ring
  filter_upwards
    [eventually_gt_atTop (0:ℕ),
     (tendsto_atTop.1 width_top) (Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))),
     (tendsto_atTop.1 width_top) (2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ))]
    with m hm h₁ h₂
  obtain ⟨Bad,bound,good⟩ := H τ m hτ hm hG h₁ h₂
  let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
  refine ⟨toMeasurable μ Bad,measurableSet_toMeasurable _ _,?_,?_⟩
  · rwa [measure_toMeasurable]
  · intro x hx
    obtain ⟨θ,init,flow,_,risk⟩ := good x (fun h => hx (subset_toMeasurable μ _ h))
    refine ⟨θ,init,flow,risk,original_limits_of_finite_total_residual θ hG flow ?_⟩
    exact risk.trans_lt ENNReal.ofReal_lt_top
#print axioms original_limits_of_finite_total_residual
#print axioms original_training_high_probability_every_group
end
end MAIS.O53
