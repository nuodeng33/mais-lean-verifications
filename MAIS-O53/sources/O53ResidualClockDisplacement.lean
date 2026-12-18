import O53PhysicalLossGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

open Set MeasureTheory
namespace MAIS.O53
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A first-exit argument for the quadratic speed bound. The integral budget
is explicit, not inferred solely from smoothness or from finite width. -/
theorem quadratic_residual_clock_displacement
    (f v : ℝ → V) (P : ℝ → ℝ) (B T : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t)
    (hv : ContinuousOn v (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (speed : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ 4*‖f t‖^2 * P t)
    (budget : ∀ t ∈ Icc 0 T, (∫ s in 0..t, P s) ≤ B)
    (positive : 0 < ‖f 0‖) (small : 32*B*‖f 0‖ < 1) :
    ∀ t ∈ Icc 0 T, ‖f t - f 0‖ ≤ 8*B*‖f 0‖^2 := by
  let R := ‖f 0‖
  let gap := fun t => ‖f t - f 0‖
  have cf : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn gap (Icc 0 T) :=
    (cf.sub continuousOn_const).norm
  have g0 : gap 0 = 0 := by simp [gap]
  have hr : 0 < R := positive
  have short : 8*B*R^2 < R/4 := by
    have H := mul_lt_mul_of_pos_right small hr
    nlinarith only [H]
  have est (t : ℝ) (ht : t ∈ Icc 0 T) (room : ∀ s ∈ Icc 0 t, gap s ≤ R/4) :
      gap t ≤ 8*B*R^2 := by
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have intv := (hv.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
    have intP := (hP.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
    have ftc : (∫ s in 0..t, v s) = f t - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by simpa only [uIcc_of_le ht.1] using fun s hs => hf s (sub hs)) intv
    have speed' (s : ℝ) (hs : s ∈ Icc 0 t) : ‖v s‖ ≤ (8*R^2)*P s := by
      have nn : ‖f s‖ ≤ (5/4)*R := by
        have H := norm_add_le (f s - f 0) (f 0)
        rw [sub_add_cancel] at H
        linarith [room s hs]
      have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (5/4)*R)).mpr nn
      have gg : 4*‖f s‖^2 ≤ 8*R^2 := by nlinarith only [sq,sq_nonneg R]
      exact (speed s (sub hs)).trans (mul_le_mul_of_nonneg_right gg (hp s (sub hs)))
    calc
      gap t = ‖∫ s in 0..t, v s‖ := by rw [ftc]
      _ ≤ ∫ s in 0..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in 0..t, (8*R^2)*P s :=
        intervalIntegral.integral_mono_on ht.1 intv.norm (intP.const_mul _) speed'
      _ = (8*R^2) * ∫ s in 0..t, P s := intervalIntegral.integral_const_mul _ _
      _ ≤ 8*B*R^2 := by
        have hh := mul_le_mul_of_nonneg_left (budget t ht) (show 0 ≤ 8*R^2 by positivity)
        nlinarith only [hh]
  have none : ¬ ∃ s ∈ Icc 0 T, gap s = R/4 := by
    rintro ⟨s,hs,hsg⟩
    let K : Set ℝ := Icc 0 T ∩ gap ⁻¹' {R/4}
    have kc : IsCompact K := isCompact_Icc.of_isClosed_subset (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u,hu,hmin⟩ := kc.exists_isLeast ⟨s,hs,hsg⟩
    have hut : u ∈ Icc 0 T := hu.1
    have hue : gap u = R/4 := hu.2
    have room (q : ℝ) (hq : q ∈ Icc 0 u) : gap q ≤ R/4 := by
      by_contra! big
      have setsub : Icc 0 q ⊆ Icc 0 T := Icc_subset_Icc_right (hq.2.trans hut.2)
      obtain ⟨w,hw,hwv⟩ := intermediate_value_Icc hq.1 (cg.mono setsub)
        (show R/4 ∈ Icc (gap 0) (gap q) by rw [g0]; constructor <;> linarith)
      have wq : w < q := lt_of_le_of_ne hw.2 (fun eq => by subst w; linarith)
      have memK : w ∈ K := ⟨setsub hw,hwv⟩
      exact (not_lt_of_ge (hmin memK)) (wq.trans_le hq.2)
    have H := est u hut room
    linarith
  intro t ht
  apply est t ht
  intro s hs
  by_contra! big
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right (hs.2.trans ht.2)
  obtain ⟨w,hw,hwv⟩ := intermediate_value_Icc hs.1 (cg.mono sub)
    (show R/4 ∈ Icc (gap 0) (gap s) by rw [g0]; constructor <;> linarith)
  exact none ⟨w,sub hw,hwv⟩

variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

theorem actual_neuron_residual_budget_displacement
    (θ : ℝ → Fin m → Neuron G) (i : Fin m) (B τ T : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hasFlow : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s => embedRawTriple ((θ s i).u,(θ s i).v,(θ s i).w))
      (packedResidualVector (θ t) (embedRawTriple ((θ t i).u,(θ t i).v,(θ t i).w))) t)
    (hv : ContinuousOn (fun t => packedResidualVector (θ t)
      (embedRawTriple ((θ t i).u,(θ t i).v,(θ t i).w))) (Icc 0 T))
    (hp : ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T))
    (budget : ∀ t ∈ Icc 0 T, (∫ s in 0..t, fullResidual (θ s)) ≤ B/τ)
    (nz : 0 < ‖embedRawTriple ((θ 0 i).u,(θ 0 i).v,(θ 0 i).w)‖)
    (small : 32*(B/τ)*‖embedRawTriple ((θ 0 i).u,(θ 0 i).v,(θ 0 i).w)‖ < 1) :
    ∀ t ∈ Icc 0 T,
    ‖embedRawTriple ((θ t i).u,(θ t i).v,(θ t i).w) -
      embedRawTriple ((θ 0 i).u,(θ 0 i).v,(θ 0 i).w)‖ ≤
      8*B*‖embedRawTriple ((θ 0 i).u,(θ 0 i).v,(θ 0 i).w)‖^2/τ := by
  have np (t : ℝ) : 0 ≤ fullResidual (θ t) := by
    rw [← fullResidual_wrong_sum (θ t)]
    apply div_nonneg _ (sq_nonneg _)
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      Finset.sum_nonneg (fun c _ => classWeight_nonneg (logit (θ t) a b) c)))
  have H := quadratic_residual_clock_displacement _ _ _ (B/τ) T hT (div_nonneg hB hτ.le)
    hasFlow hv hp (fun t _ => np t)
    (fun t _ => packed_residual_vector_bound (θ t)
      (embedRawTriple ((θ t i).u,(θ t i).v,(θ t i).w))) budget nz small
  intro t ht
  convert H t ht using 1
  ring

#print axioms actual_neuron_residual_budget_displacement
#print axioms quadratic_residual_clock_displacement
end
end MAIS.O53
