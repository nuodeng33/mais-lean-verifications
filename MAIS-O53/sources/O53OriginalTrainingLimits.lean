import O53OriginalGlobalGaussianBudget

open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Group G] {m : ℕ}

private theorem exists_small_of_uniform_integral (f : ℝ → ℝ) (C : ℝ)
    (hf : ContinuousOn f (Ici 0)) (B : ∀ T ≥ 0, (∫ t in 0..T, f t) ≤ C)
    (ε : ℝ) (he : 0 < ε) : ∃ t ≥ 0, f t < ε := by
  by_contra! H
  let T := (max C 0 + 1)/ε
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have I : IntervalIntegrable f volume 0 T :=
    (hf.mono (show Icc 0 T ⊆ Ici 0 from fun _ hx => hx.1)).intervalIntegrable_of_Icc hT
  have mono : (∫ _t in 0..T, ε) ≤ ∫ t in 0..T, f t :=
    intervalIntegral.integral_mono_on hT (intervalIntegrable_const) I (fun t ht => H t ht.1)
  have hB := mono.trans (B T hT)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hB
  have e : T*ε = max C 0 + 1 := div_mul_cancel₀ _ he.ne'
  rw [e] at hB
  linarith [le_max_left C 0]

/-- Finite total residual time forces the exact original full-table loss
to vanish. This does not assert convergence of neuron-purity fractions. -/
theorem original_loss_tendsto_zero_of_finite_budget
    (θ : ℝ → Fin m → Neuron G) (hG : 1 < Fintype.card G) (C : ℝ)
    (D : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t)
    (budget : ∀ T ≥ 0, (∫ t in 0..T, fullResidual (θ t)) ≤ C) :
    Tendsto (fun t => loss (θ t)) atTop (𝓝 0) := by
  let z := fun t => packFlat (θ t)
  have dz (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt z (flatOriginalVelocity (z t)) t := flat_derivative_of_blocks θ t (D t ht)
  have cp : ContinuousOn (fun t => fullResidual (θ t)) (Ici 0) := by
    simpa [z,Function.comp_def,flat_neuron_roundtrip] using
      (original_flat_residual_continuous (G:=G) (m:=m)).comp_continuousOn (HasDerivAt.continuousOn dz)
  have F (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => loss (θ t)) (-originalSpeedSq (θ t)) t :=
    original_loss_dissipation θ t (D t ht)
  have anti : AntitoneOn (fun t => loss (θ t)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (HasDerivAt.continuousOn F) ?_ ?_
    · exact fun t ht => (F t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(F t (interior_subset ht)).deriv,neg_nonpos]
      unfold originalSpeedSq
      positivity
  let N : ℝ := (Fintype.card G : ℝ)^2
  have Np : 0 < N := by dsimp [N]; positivity
  refine tendsto_order.2 ⟨fun c hc => ?_,fun c hc => ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t _ using
      hc.trans (original_loss_and_residual_positive (θ t) hG).1
  · let e := (1-Real.exp (-(N*c)))/N
    have ep : 0 < e := by
      have neg : -(N*c) < 0 := neg_lt_zero.mpr (mul_pos Np hc)
      exact div_pos (sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr neg)) Np
    obtain ⟨t,t0,pt⟩ := exists_small_of_uniform_integral _ C cp budget e ep
    have A := exact_residual_soft_margin_factor (θ t)
    rw [totalTableLogLoss_eq] at A
    change 1-Real.exp (-(N*loss (θ t))) ≤ N*fullResidual (θ t) at A
    have b := (lt_div_iff₀ Np).mp pt
    change fullResidual (θ t)*N < 1-Real.exp (-(N*c)) at b
    have Et : Real.exp (-(N*c)) < Real.exp (-(N*loss (θ t))) := by linarith
    have Lt : loss (θ t) < c := by
      have L := Real.exp_lt_exp.mp Et
      by_contra! ge
      have v := mul_le_mul_of_nonneg_left ge Np.le
      linarith only [v,L]
    filter_upwards [eventually_ge_atTop t] with s hs
    exact (anti t0 (t0.trans hs) hs).trans_lt Lt

theorem original_margins_tendsto_top_of_loss_zero (θ : ℝ → Fin m → Neuron G)
    (hG : 1 < Fintype.card G) (h : Tendsto (fun t => loss (θ t)) atTop (𝓝 0))
    (a b c : G) (hc : c ≠ a*b) :
    Tendsto (fun t => logit (θ t) a b (a*b)-logit (θ t) a b c) atTop atTop := by
  let N : ℝ := (Fintype.card G : ℝ)^2
  have total : Tendsto (fun t => totalTableLogLoss (θ t)) atTop (𝓝 0) := by
    have Z : Tendsto (fun _ : ℝ => N) atTop (𝓝 N) := tendsto_const_nhds
    simpa [N,totalTableLogLoss_eq] using Z.mul h
  apply tendsto_atTop.2
  intro R
  let d := Real.log (1+Real.exp (-R))
  have dp : 0 < d := Real.log_pos (by linarith [Real.exp_pos (-R)])
  filter_upwards [(tendsto_order.1 total).2 d dp] with t ht
  have B : 0 < Real.exp (totalTableLogLoss (θ t))-1 := by
    have P : 0 < totalTableLogLoss (θ t) := by
      rw [totalTableLogLoss_eq]
      exact mul_pos (by positivity) (original_loss_and_residual_positive (θ t) hG).1
    exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr P)
  have U := Real.exp_lt_exp.mpr ht
  change Real.exp _ < Real.exp (Real.log _) at U
  rw [Real.exp_log (by positivity)] at U
  have V : Real.exp (totalTableLogLoss (θ t))-1 < Real.exp (-R) := by linarith
  have Hlog := Real.log_lt_log B V
  rw [Real.log_exp] at Hlog
  have lower : R < exactSoftMargin (θ t) := by unfold exactSoftMargin; linarith
  exact (lower.trans_le (exact_soft_margin_le_each (θ t) a b c hc)).le

theorem original_radius_tendsto_top_of_loss_zero (θ : ℝ → Fin m → Neuron G)
    (hG : 1 < Fintype.card G) (h : Tendsto (fun t => loss (θ t)) atTop (𝓝 0)) :
    Tendsto (fun t => originalRadius (θ t)) atTop atTop := by
  have exists_c : (Finset.univ.erase (1:G)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1:G)),Finset.card_univ]
    omega
  obtain ⟨c,hc⟩ := exists_c
  have hc' : c ≠ (1:G)*1 := by simpa using (Finset.mem_erase.mp hc).1
  let q := fun z : FlatState m G => logit (flatNeuron z) 1 1 (1*1)-logit (flatNeuron z) 1 1 c
  have cont : Continuous q :=
    (smooth_logit 1 1 (1*1)).continuous.sub (smooth_logit 1 1 c).continuous
  have qTop := original_margins_tendsto_top_of_loss_zero θ hG h 1 1 c hc'
  apply tendsto_atTop.2
  intro R
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : FlatState m G) (max R 0)).exists_bound_of_continuousOn
    cont.continuousOn
  filter_upwards [(tendsto_atTop.1 qTop) (C+1)] with t ht
  by_contra! H
  have rad : originalRadius (θ t) = ‖packFlat (θ t)‖ := by
    unfold originalRadius
    rw [← flat_neuron_roundtrip (θ t),←flat_norm_is_original,pack_flat_roundtrip,Real.sqrt_sq (norm_nonneg _)]
  have b : packFlat (θ t) ∈ Metric.closedBall (0 : FlatState m G) (max R 0) := by
    rw [Metric.mem_closedBall,dist_zero_right,←rad]
    exact H.le.trans (le_max_left _ _)
  have A := hC _ b
  have P := le_abs_self (q (packFlat (θ t)))
  simp only [q,flat_neuron_roundtrip] at P
  rw [Real.norm_eq_abs] at A
  simp only [q,flat_neuron_roundtrip] at A
  linarith only [A,P,ht]

#print axioms original_loss_tendsto_zero_of_finite_budget
#print axioms original_margins_tendsto_top_of_loss_zero
#print axioms original_radius_tendsto_top_of_loss_zero
end
end MAIS.O53
