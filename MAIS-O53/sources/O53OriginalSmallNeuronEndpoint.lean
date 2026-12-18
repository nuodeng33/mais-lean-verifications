import O53OriginalTrainingLimits
import O53ResidualClockDisplacement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MAIS.O53
noncomputable section

private theorem finite_path_from_clock
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f v : ℝ → V) (P : ℝ → ℝ) (C : ℝ) (cn : 0 ≤ C)
    (flow : ∀ t ≥ 0, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (Ici 0)) (hp : ContinuousOn P (Ici 0))
    (pn : ∀ t ≥ 0, 0 ≤ P t) (speed : ∀ t ≥ 0, ‖v t‖ ≤ C*P t)
    (B : ℝ) (budget : ∀ T ≥ 0, (∫ t in 0..T, P t) ≤ B) :
    Tendsto f atTop (𝓝 (f 0 + ∫ t in Ioi 0, v t)) ∧
      (∫ t in Ioi 0, ‖v t‖) ≤ C*B := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have aeP : 0 ≤ᵐ[μ] P :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => pn t ht.le)
  have pInt : IntegrableOn P (Ioi 0) := by
    refine ⟨(hp.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal aeP).2
      ((training_lintegral_of_uniform_cutoffs P B hp pn budget).trans_lt ENNReal.ofReal_lt_top)
  have vInt : IntegrableOn v (Ioi 0) :=
    (pInt.const_mul C).mono' ((hv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => speed t ht.le))
  have convergence := intervalIntegral_tendsto_integral_Ioi 0 vInt tendsto_id
  have x : Tendsto (fun T : ℝ => f 0 + ∫ t in 0..T, v t) atTop
      (𝓝 (f 0 + ∫ t in Ioi 0, v t)) := tendsto_const_nhds.add convergence
  constructor
  · refine x.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have IT := (hv.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).intervalIntegrable_of_Icc (μ:=volume) hT
    have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hT] using fun t (ht : t∈Icc 0 T) => flow t ht.1) IT
    rw [FTC,add_sub_cancel]
  · have pBound : (∫ t in Ioi 0, P t) ≤ B := by
      exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 pInt tendsto_id)
        ((eventually_ge_atTop (0:ℝ)).mono (fun T hT => budget T hT))
    calc
      (∫ t in Ioi 0, ‖v t‖) ≤ ∫ t in Ioi 0, C*P t := by
        exact integral_mono_ae vInt.norm (pInt.const_mul C)
          ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => speed t ht.le))
      _ = C*(∫ t in Ioi 0, P t) := integral_const_mul _ _
      _ ≤ C*B := mul_le_mul_of_nonneg_left pBound cn

variable {G : Type*} [Fintype G] [DecidableEq G] [Group G] {m : ℕ}

/-- The same small original neuron stays within the fixed motion room,
has finite total physical path length, and has a finite limiting endpoint. -/
theorem original_small_neuron_endpoint (θ : ℝ → Fin m → Neuron G) (i : Fin m)
    (B : ℝ) (hB : 0 ≤ B) (hG : 1 < Fintype.card G)
    (flow : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s => packedNeuron (θ s) j) (originalVelocity (θ t) j) t)
    (budget : ∀ T ≥ 0, (∫ s in 0..T, fullResidual (θ s)) ≤ B)
    (pos : 0 < ‖packedNeuron (θ 0) i‖) (small : 32*B*‖packedNeuron (θ 0) i‖ < 1) :
    let f := fun t => packedNeuron (θ t) i
    let v := fun t => originalVelocity (θ t) i
    (∀ t ≥ 0, ‖f t-f 0‖ ≤ 8*B*‖f 0‖^2) ∧
      Tendsto f atTop (𝓝 (f 0 + ∫ t in Ioi 0, v t)) ∧
        (∫ t in Ioi 0, ‖v t‖) ≤ 8*B*‖f 0‖^2 := by
  intro f v
  let z := fun t => packFlat (θ t)
  let P := fun t => fullResidual (θ t)
  have dz : ContinuousOn z (Ici 0) := HasDerivAt.continuousOn
    (fun t ht => flat_derivative_of_blocks θ t (flow t ht))
  have pc : ContinuousOn P (Ici 0) := by
    simpa [P,z,Function.comp_def,flat_neuron_roundtrip] using
      original_flat_residual_continuous.comp_continuousOn dz
  have vc : ContinuousOn v (Ici 0) := by
    have res := (flatBlock i).continuous.comp_continuousOn
      (original_flat_velocity_contDiff.continuous.comp_continuousOn dz)
    simpa [v,z,Function.comp_def,flat_block_velocity,flat_neuron_roundtrip] using res
  have pn (t : ℝ) (_ : 0 ≤ t) : 0 ≤ P t :=
    (original_loss_and_residual_positive (θ t) hG).2.le
  have sp (t : ℝ) (_ : 0 ≤ t) : ‖v t‖ ≤ 4*‖f t‖^2*P t :=
    packed_residual_vector_bound (θ t) (packedNeuron (θ t) i)
  have move (t : ℝ) (ht : 0 ≤ t) : ‖f t-f 0‖ ≤ 8*B*‖f 0‖^2 := by
    have HS : Icc 0 t ⊆ Ici 0 := fun _ hx => hx.1
    exact quadratic_residual_clock_displacement f v P B t ht hB
      (fun s hs => flow s hs.1 i) (vc.mono HS) (pc.mono HS)
      (fun s hs => pn s hs.1) (fun s hs => sp s hs.1)
      (fun s hs => budget s hs.1) pos small t ⟨ht,le_rfl⟩
  refine ⟨move,?_⟩
  have bound (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ (8*‖f 0‖^2)*P t := by
    have q := move t ht
    have t₁ := mul_lt_mul_of_pos_right small pos
    have tri := norm_add_le (f t-f 0) (f 0)
    rw [sub_add_cancel] at tri
    have n : ‖f t‖ ≤ (5/4)*‖f 0‖ := by nlinarith only [tri,q,t₁]
    have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (5/4)*‖f 0‖)).2 n
    have e : 4*‖f t‖^2 ≤ 8*‖f 0‖^2 := by nlinarith only [sq,sq_nonneg ‖f 0‖]
    exact (sp t ht).trans (mul_le_mul_of_nonneg_right e (pn t ht))
  obtain ⟨L,vlen⟩ := finite_path_from_clock f v P (8*‖f 0‖^2) (by positivity)
    (fun t ht => flow t ht i) vc pc pn bound B budget
  exact ⟨L,vlen.trans (by ring_nf; exact le_rfl)⟩

#print axioms original_small_neuron_endpoint
end
end MAIS.O53
