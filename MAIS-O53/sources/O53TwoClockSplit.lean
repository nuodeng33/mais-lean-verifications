import O53MarginEnergyEntropy
open Set MeasureTheory
namespace MAIS.O53
noncomputable section

/-- If the residual clock's cutoff is exceeded, the margin hits its target
at an earlier (or equal-clock) time. No strictly increasing clock or time
reparametrization is assumed. -/
theorem entry_before_residual_cutoff (C g : ℝ → ℝ) (T L M : ℝ)
    (ht : 0 ≤ T) (hL : 0 ≤ L) (cz : C 0 = 0)
    (cc : ContinuousOn C (Icc 0 T)) (gc : ContinuousOn g (Icc 0 T))
    (cm : MonotoneOn C (Icc 0 T)) (gm : MonotoneOn g (Icc 0 T))
    (initial : g 0 ≤ M)
    (grows : ∀ t ∈ Icc 0 T, C t = L → M ≤ g t) :
    C T ≤ L ∨ ∃ s ∈ Icc 0 T, C s ≤ L ∧ g s = M ∧
      ∀ t ∈ Icc 0 s, g t ≤ M := by
  by_cases last : C T ≤ L
  · exact Or.inl last
  right
  obtain ⟨r,hr,hC⟩ := intermediate_value_Icc ht cc
    (show L ∈ Icc (C 0) (C T) by exact ⟨by simpa only [cz] using hL, (lt_of_not_ge last).le⟩)
  have sub : Icc 0 r ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.trans hr.2⟩
  obtain ⟨s,hs,hg⟩ := intermediate_value_Icc hr.1 (gc.mono sub)
    (show M ∈ Icc (g 0) (g r) from ⟨initial,grows r hr hC⟩)
  refine ⟨s,sub hs,?_,hg,?_⟩
  · rw [← hC]; exact cm (sub hs) hr hs.2
  · intro t h
    rw [← hg]
    exact gm (sub ⟨h.1,h.2.trans hs.2⟩) (sub hs) h.2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}

/-- Nonnegativity of the actual residual makes its primitive nondecreasing. -/
theorem original_residual_clock_monotone (θ : ℝ → Fin m → Neuron G) (T : ℝ)
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T)) :
    MonotoneOn (fun t => ∫ v in 0..t, fullResidual (θ v)) (Icc 0 T) := by
  intro x hx y hy hxy
  let P := fun t => fullResidual (θ t)
  have c1 : ContinuousOn P (Icc 0 x) := Pp.mono (fun _ h => ⟨h.1,h.2.trans hx.2⟩)
  have c2 : ContinuousOn P (Icc x y) :=
    Pp.mono (fun _ h => ⟨hx.1.trans h.1,h.2.trans hy.2⟩)
  have hxI := c1.intervalIntegrable_of_Icc (μ := volume) hx.1
  have hxyI := c2.intervalIntegrable_of_Icc (μ := volume) hxy
  change (∫ v in 0..x, P v) ≤ ∫ v in 0..y, P v
  have h₀ : 0 ≤ ∫ t in x..y, P t := by
    apply intervalIntegral.integral_nonneg hxy
    intro t _
    unfold P fullResidual
    apply div_nonneg _ (sq_nonneg _)
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      sub_nonneg.mpr (scoreProb_le_one (θ t) a b (a*b))))
  have h := intervalIntegral.integral_add_adjacent_intervals hxI hxyI
  linarith

theorem original_flow_margin_monotone (θ : ℝ → Fin m → Neuron G) (T : ℝ)
    (hf : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (originalVelocity (θ t) i) t)
    (lp : ∀ t ∈ Icc 0 T, 0 < loss (θ t)) :
    ContinuousOn (fun t => exactSoftMargin (θ t)) (Icc 0 T) ∧
      MonotoneOn (fun t => exactSoftMargin (θ t)) (Icc 0 T) := by
  let N : ℝ := (Fintype.card G : ℝ)^2
  let S := fun t => originalSpeedSq (θ t)
  let C := fun t => (1-Real.exp (-(N*loss (θ t))))/N
  have hn : 0 < N := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_pos c _
  have cp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < C t := by
    apply div_pos _ hn
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hn (lp t ht))))
  have sn (t : ℝ) : 0 ≤ S t := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have gd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => exactSoftMargin (θ s)) (S t / C t) t := by
    have L' : HasDerivAt (fun s => loss (θ s)) (-(Real.sqrt (S t)^2)) t := by
      simpa only [Real.sq_sqrt (sn t),S] using original_loss_dissipation θ t (hf t ht)
    simpa only [exactSoftMargin,totalTableLogLoss_eq,C,N,Real.sq_sqrt (sn t)] using
      soft_margin_deriv_of_exact_loss (fun s => loss (θ s)) N (Real.sqrt (S t)) t hn (lp t ht) L'
  have hc : ContinuousOn (fun s => exactSoftMargin (θ s)) (Icc 0 T) :=
    fun t ht => (gd t ht).continuousAt.continuousWithinAt
  refine ⟨hc,monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc
    (fun t ht => (gd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_⟩
  intro t ht
  rw [(gd t (interior_subset ht)).deriv]
  exact div_nonneg (sn t) (cp t (interior_subset ht)).le

/-- Actual early energy and actual late residual bound combined.
The hypothesis is the early margin gain at an attained clock cutoff,
not eventual entry and not a presupposed bound on the full integral. -/
theorem original_finite_residual_budget_of_cutoff_gain
    (θ : ℝ → Fin m → Neuron G) (T L M : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 < M) (hG : 1 < Fintype.card G)
    (hf : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (originalVelocity (θ t) i) t)
    (rp : ∀ t ∈ Icc 0 T, 0 < originalRadius (θ t))
    (lp : ∀ t ∈ Icc 0 T, 0 < loss (θ t))
    (Ap : ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc 0 T))
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T))
    (gain : ∀ t ∈ Icc 0 T, (∫ v in 0..t, fullResidual (θ v)) = L →
      M ≤ exactSoftMargin (θ t)) :
    (∫ v in 0..T, fullResidual (θ v)) ≤ L +
      (originalNormSq (θ 0) +
        6*(M + Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))) * L)/(3*M) := by
  let P := fun t => fullResidual (θ t)
  let g := fun t => exactSoftMargin (θ t)
  let Q := fun t => ∫ v in 0..t, P v
  let C := M + Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))
  have norm_nonneg (t : ℝ) : 0 ≤ originalNormSq (θ t) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have Lc : 0 ≤ C := by
    have h1 : 1 ≤ (Fintype.card G : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card G by omega)
    have h2 : 1 ≤ ((Fintype.card G-1 : ℕ) : ℝ) := by exact_mod_cast
      (show 1 ≤ Fintype.card G-1 by omega)
    have h3 : 1 ≤ 2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ h1)) h2
    exact add_nonneg hM.le (Real.log_nonneg h3)
  have htail (s : ℝ) (hs : s ∈ Icc 0 T) (hgs : M ≤ g s) :
      (∫ t in s..T, P t) ≤ originalNormSq (θ s)/(3*M) := by
    have sub : Icc s T ⊆ Icc 0 T := fun _ h => ⟨hs.1.trans h.1,h.2⟩
    have h := original_flow_residual_tail θ s T hs.2 (fun t ht => hf t (sub ht))
      (fun t ht => rp t (sub ht)) (fun t ht => lp t (sub ht)) (Ap.mono sub)
      (Pp.mono sub) (hM.trans_le hgs)
    rw [originalRadius,Real.sq_sqrt (norm_nonneg s)] at h
    exact h.trans (div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
      (mul_le_mul_of_nonneg_left hgs (by norm_num)))
  change Q T ≤ L+(originalNormSq (θ 0)+6*C*L)/(3*M)
  by_cases start : M ≤ g 0
  · have h := htail 0 ⟨le_rfl,hT⟩ start
    exact h.trans ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 6*C*L)) (by positivity)).trans
      (le_add_of_nonneg_left hL))
  have hi := Pp.intervalIntegrable_of_Icc (μ:=volume) hT
  have qc : ContinuousOn Q (Icc 0 T) :=
    uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hg := original_flow_margin_monotone θ T hf lp
  rcases entry_before_residual_cutoff Q g T L M hT hL (by simp [Q]) qc hg.1
      (original_residual_clock_monotone θ T Pp) hg.2 (le_of_not_ge start) gain with small | hit
  · exact small.trans (le_add_of_nonneg_right (div_nonneg
      (add_nonneg (norm_nonneg 0) (by positivity : 0 ≤ 6*C*L)) (by positivity)))
  obtain ⟨s,hs,qs,gs,below⟩ := hit
  have sub : Icc 0 s ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.trans hs.2⟩
  have positive_loss (t : ℝ) (ht : t ∈ Icc 0 s) : 0 < totalTableLogLoss (θ t) := by
    rw [totalTableLogLoss_eq]
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_pos (pow_pos c _) (lp t (sub ht))
  have E := original_energy_bound_before_entry θ 0 s M hs.1 hG hM.le
    (fun t ht => hf t (sub ht)) positive_loss below (Ap.mono sub) (Pp.mono sub)
  change originalNormSq (θ s) ≤ originalNormSq (θ 0) + 6*C*Q s at E
  have E' := E.trans (add_le_add_right (mul_le_mul_of_nonneg_left qs (by positivity : 0 ≤ 6*C)) _)
  have after := (htail s hs (le_of_eq gs.symm)).trans
    (div_le_div_of_nonneg_right E' (by positivity : 0 ≤ 3*M))
  have c2 : ContinuousOn P (Icc s T) := Pp.mono (fun _ h => ⟨hs.1.trans h.1,h.2⟩)
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((Pp.mono sub).intervalIntegrable_of_Icc (μ:=volume) hs.1)
    (c2.intervalIntegrable_of_Icc (μ:=volume) hs.2)
  change Q s + (∫ t in s..T, P t) = Q T at split
  rw [← split]
  exact add_le_add qs after

#print axioms original_finite_residual_budget_of_cutoff_gain
#print axioms entry_before_residual_cutoff
#print axioms original_residual_clock_monotone
#print axioms original_flow_margin_monotone
end
end MAIS.O53
