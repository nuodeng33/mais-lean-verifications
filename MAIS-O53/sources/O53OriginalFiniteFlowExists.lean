import O53OriginalVelocitySmooth
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Metric
open scoped BigOperators NNReal
namespace MAIS.O53
noncomputable section

private theorem compact_field_has_window {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : V → V) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (x : V) (T : ℝ) (hT : 0 ≤ T) :
    ∃ z : ℝ → V, z 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivAt z (f (z t)) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hf (by decide)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf.continuous
  let L : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  let a : ℝ≥0 := ⟨(L:ℝ)*(T+1)+1,by positivity⟩
  let t₀ : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith⟩
  have hb (y : V) (_ : y ∈ closedBall x a) : ‖f y‖ ≤ (L:ℝ) :=
    (hB y).trans (le_max_left _ _)
  have hm : (L:ℝ)*max (T+1-t₀) (t₀-(-1:ℝ)) ≤ (a:ℝ)-(0:ℝ≥0) := by
    change (L:ℝ)*max (T+1-0) (0-(-1)) ≤ (L:ℝ)*(T+1)+1-(0:ℝ)
    rw [sub_zero,max_eq_left (by linarith)]
    linarith
  obtain ⟨z,z0,hz⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    (IsPicardLindelof.of_time_independent (f := f) (x₀ := x) (t₀ := t₀)
      (r := 0) hb hK.lipschitzOnWith hm)
  refine ⟨z,z0,fun t ht => ?_⟩
  have hl : -1 < t := by linarith [ht.1]
  have hr : t < T+1 := by linarith [ht.2]
  exact (hz t ⟨hl.le,hr.le⟩).hasDerivAt (Icc_mem_nhds hl hr)

variable {G : Type*} [Fintype G] {m : ℕ}

def flatBlock (i : Fin m) : FlatState m G →L[ℝ] JointPhysicalRaw G :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × G => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 × G =>
      PiLp.proj (𝕜:=ℝ) 2 (β:=fun _ : Fin m × (Fin 3 × G) => ℝ) (i,j))

omit [Fintype G] in
theorem flat_block_eq (z : FlatState m G) (i : Fin m) :
    flatBlock i z = packedNeuron (flatNeuron z) i := by
  ext j
  rw [flat_pack_coord]
  rfl

theorem flat_norm_is_original (z : FlatState m G) :
    ‖z‖^2 = originalNormSq (flatNeuron z) := by
  simp only [originalNormSq, EuclideanSpace.real_norm_sq_eq, flat_pack_coord]
  exact Fintype.sum_prod_type _

theorem flat_block_velocity [DecidableEq G] [Mul G] (z : FlatState m G) (i : Fin m) :
    flatBlock i (flatOriginalVelocity z) = originalVelocity (flatNeuron z) i := by
  ext j
  rfl

/-- Exact original gradient flow on any specified nonnegative finite window.
Neither local existence nor attainment of a bounded auxiliary trajectory is
assumed. The cutoff is removed using the original radial energy inequality. -/
theorem original_flow_exists_on_window [DecidableEq G] [Group G] (x : FlatState m G) (T : ℝ)
    (hT : 0 ≤ T) (hG : 1 < Fintype.card G) :
    ∃ θ : ℝ → Fin m → Neuron G, θ 0 = flatNeuron x ∧
      ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
        (originalVelocity (θ t) i) t := by
  let R := ‖x‖^2 + 6*((Fintype.card G-1 : ℕ):ℝ)*T + 1
  have Rpos : 0 < R := by dsimp [R]; positivity
  have R1 : 1 ≤ R := by
    dsimp [R]
    have : 0 ≤ ‖x‖^2 + 6*((Fintype.card G-1 : ℕ):ℝ)*T := by positivity
    linarith
  let b : ContDiffBump (0 : FlatState m G) := ⟨R,R+1,Rpos,by linarith⟩
  let f := fun y : FlatState m G => b y • flatOriginalVelocity y
  have smooth : ContDiff ℝ 1 f := b.contDiff.smul original_flat_velocity_contDiff
  have compact : HasCompactSupport f := b.hasCompactSupport.smul_right
  obtain ⟨z,z0,hz⟩ := compact_field_has_window f smooth compact x T hT
  let θ := fun t => flatNeuron (z t)
  let χ := fun t => b (z t)
  refine ⟨θ,by simp [θ,z0],?_⟩
  apply original_flow_from_cutoff_on_window θ χ T R hG
  · rw [show θ 0 = flatNeuron x by simp [θ,z0],← flat_norm_is_original]
    dsimp [R]; linarith
  · exact fun _ _ => ⟨b.nonneg,b.le_one⟩
  · intro t _ ht
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right]
    have h : ‖z t‖^2 ≤ R := (flat_norm_is_original (z t)).trans_le ht
    change ‖z t‖ ≤ R
    by_contra! bad
    nlinarith only [h,R1,bad,mul_pos (sub_pos.mpr bad) (show 0 < ‖z t‖+R by positivity)]
  · intro t ht i
    have D := (flatBlock i).hasFDerivAt.comp_hasDerivAt t (hz t ht)
    rw [show (⇑(flatBlock i) ∘ z) = (fun s => packedNeuron (θ s) i) from
      funext (fun s => flat_block_eq (z s) i)] at D
    simpa only [f, map_smul, flat_block_velocity, θ, χ] using D

#print axioms original_flow_exists_on_window
end
end MAIS.O53
