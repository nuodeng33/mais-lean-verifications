import O34FirstOrderLower
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz
namespace O34
noncomputable section
open Filter Set
open scoped Topology BigOperators
variable {I : Type*} [Fintype I]

theorem zeroSupport_sub_le_norm (v z w : I → ℝ)
    (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0) :
    zeroSupport v z-zeroSupport v w ≤ ‖z-w‖ := by
  obtain ⟨q,hq,hz⟩ := zeroSupport_attains v z hp hn
  have hw := zeroSupport_upper_at v w q hq
  have hdiff : mixDot z q-mixDot w q = mixDot (z-w) q := by
    unfold mixDot
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hB (i : I) : |(z-w) i| ≤ ‖z-w‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (z-w) i
  have H := mixDot_bound hq.1 hB
  have hh := abs_sub_abs_le_abs_sub (mixDot z q) (mixDot w q)
  rw [hdiff] at hh
  linarith only [hz,hw,H,hh]

theorem zeroSupport_lipschitz (v z w : I → ℝ)
    (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0) :
    |zeroSupport v z-zeroSupport v w| ≤ ‖z-w‖ := by
  apply abs_le.mpr
  refine ⟨?_,zeroSupport_sub_le_norm v z w hp hn⟩
  have hh := zeroSupport_sub_le_norm v w z hp hn
  rw [norm_sub_rev] at hh
  linarith

theorem zeroSupport_continuous (v : I → ℝ) (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0) :
    Continuous (zeroSupport v) := by
  have hl : LipschitzWith 1 (zeroSupport v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq,dist_eq_norm] using zeroSupport_lipschitz v x y hp hn
  exact hl.continuous

/-- Joint sequence form of the original Theorem 7.2, for nonzero
perturbation scales of either sign, and directions in the full finite
vector space (no feasibility condition). -/
theorem firstOrder_joint_sequence (v z : I → ℝ) (ε : ℕ → ℝ) (w : ℕ → I → ℝ)
    (hp : ∃ i, 0 < v i) (hn : ∃ i, v i < 0)
    (he : Tendsto ε atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, ε n ≠ 0) :
    Tendsto (fun n => finitePairGauge v (fun i => v i+ε n*w n i)/|ε n|) atTop
      (𝓝 (zeroSupport v z/4)) := by
  obtain ⟨ip,hip⟩ := hp
  obtain ⟨im,him⟩ := hn
  let m := min (v ip) (-v im)
  have hm : 0 < m := lt_min hip (by linarith)
  have hp' : ∃ i, m ≤ v i := ⟨ip,min_le_left _ _⟩
  have hn' : ∃ i, v i ≤ -m := ⟨im,by have hh : m ≤ -v im := min_le_right _ _; linarith⟩
  let B := ‖z‖+1
  have hB0 : 0 < B := by positivity
  have hWB : ∀ᶠ n in atTop, ‖w n‖ < B :=
    (tendsto_order.1 ((continuous_norm.tendsto z).comp hw)).2 B (by dsimp [B]; linarith)
  have hEa : Tendsto (fun n => |ε n|) atTop (𝓝 0) := by simpa using he.abs
  have hsm : Tendsto (fun n => 2* |ε n| * B) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul hEa).mul_const B
  have heB : ∀ᶠ n in atTop, 2* |ε n| * B < m := (tendsto_order.1 hsm).2 m hm
  have hS : Tendsto (fun n => zeroSupport v (w n)/4) atTop (𝓝 (zeroSupport v z/4)) :=
    (((zeroSupport_continuous v ⟨ip,hip⟩ ⟨im,him⟩).tendsto z).comp hw).div_const _
  have hU : Tendsto (fun n => |ε n| *(B^2/(2*m))) atTop (𝓝 0) := by
    simpa using hEa.mul_const (B^2/(2*m))
  have hL : Tendsto (fun n => |ε n| *(B^2/(4*m))) atTop (𝓝 0) := by
    simpa using hEa.mul_const (B^2/(4*m))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => zeroSupport v (w n)/4 - |ε n| *(B^2/(4*m))) atTop
      (𝓝 (zeroSupport v z/4)) by simpa using hS.sub hL)
    (show Tendsto (fun n => zeroSupport v (w n)/4 + |ε n| *(B^2/(2*m))) atTop
      (𝓝 (zeroSupport v z/4)) by simpa using hS.add hU)
  · filter_upwards [hWB,heB,hne] with n hnB hε hnε
    have hvec (i : I) : |w n i| ≤ B := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hnB.le
    have hlo := diagonal_gauge_uniform_lower v (w n) (ε n) hm hp' hn' hvec hε.le
    apply (le_div_iff₀ (abs_pos.mpr hnε)).2
    calc
      _ = |ε n|/4*zeroSupport v (w n)-|ε n|^2*B^2/(4*m) := by ring
      _ ≤ _ := hlo
  · filter_upwards [hWB,hne] with n hnB hnε
    have hvec (i : I) : |w n i| ≤ B := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hnB.le
    have hup := diagonal_gauge_uniform_upper v (w n) (ε n) hm hp' hn' hvec
    apply (div_le_iff₀ (abs_pos.mpr hnε)).2
    calc
      _ ≤ _ := hup
      _ = _ := by ring

#print axioms zeroSupport_lipschitz
#print axioms firstOrder_joint_sequence
end
end O34
