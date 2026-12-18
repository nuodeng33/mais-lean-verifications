import O34PairSegmentGeneral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
open O34 Set Filter
open scoped Topology
namespace MAIS_O34Segment
noncomputable section

def segScore (A B u v t : ℝ) := overlap (A+u*t,B+v*t)

private theorem affine_deriv (X d t : ℝ) : HasDerivAt (fun s : ℝ => X+d*s) d t := by
  simpa using ((hasDerivAt_id t).const_mul d).const_add X

private theorem quotient_stationary (A B u v t : ℝ)
    (hx : 0 < A+u*t) (hy : B+v*t < 0)
    (hm : IsLocalMax (segScore A B u v) t) :
    u*(B+v*t)^2-v*(A+u*t)^2 = 0 := by
  let X := fun s : ℝ => A+u*s
  let Y := fun s : ℝ => B+v*s
  have hX : HasDerivAt X u t := affine_deriv A u t
  have hY : HasDerivAt Y v t := affine_deriv B v t
  have hden : X t-Y t ≠ 0 := by dsimp [X,Y]; linarith
  have hd := (hX.mul hY).neg.div (hX.sub hY) hden
  have hh : (fun s => -(X s*Y s)/(X s-Y s)) =ᶠ[𝓝 t] segScore A B u v := by
    have hhx : ∀ᶠ s in 𝓝 t, 0 < X s := hX.continuousAt (Ioi_mem_nhds hx)
    have hhy : ∀ᶠ s in 𝓝 t, Y s < 0 := hY.continuousAt (Iio_mem_nhds hy)
    filter_upwards [hhx,hhy] with s hs ht
    have hm' := mul_neg_of_pos_of_neg hs ht
    change -(X s*Y s)/(X s-Y s) = overlap (X s,Y s)
    simp [overlap,not_le.mpr hm',abs_of_neg hm',abs_of_pos hs,abs_of_neg ht,sub_eq_add_neg]
  have hz := hm.hasDerivAt_eq_zero (hd.congr_of_eventuallyEq hh.symm)
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hden)
  change -(u*Y t+X t*v)*(X t-Y t)-(-(X t*Y t))*(u-v)=0 at hz'
  change u*(Y t)^2-v*(X t)^2=0
  nlinarith only [hz']

private theorem segScore_swap (A B u v : ℝ) :
    segScore A B u v = segScore B A v u := by
  funext t
  unfold segScore overlap
  rw [mul_comm (B+v*t) (A+u*t),add_comm |B+v*t| |A+u*t|]

private theorem seg_nonneg (A B u v t : ℝ) : 0 ≤ segScore A B u v t := by
  unfold segScore overlap
  split
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

def SegmentCandidate (A B u v t : ℝ) : Prop :=
  t = 0 ∨ t = 1 ∨
    (t ∈ Ioo (0:ℝ) 1 ∧ (A+u*t)*(B+v*t) < 0 ∧
      (c2 u v ≠ 0 ∨ c1 A B u v ≠ 0 ∨ c0 A B u v ≠ 0) ∧
      c2 u v*t^2+c1 A B u v*t+c0 A B u v = 0)

theorem exact_segment_candidate_max (A B u v : ℝ) :
    ∃ t, SegmentCandidate A B u v t ∧ ∀ s ∈ Icc (0:ℝ) 1,
      segScore A B u v s ≤ segScore A B u v t := by
  have hcont : Continuous (segScore A B u v) :=
    overlap_continuous.comp (by fun_prop : Continuous (fun t : ℝ => (A+u*t,B+v*t)))
  obtain ⟨t,ht,H⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hcont.continuousOn
  by_cases h0 : t = 0
  · exact ⟨t,Or.inl h0,fun s hs => H hs⟩
  by_cases h1 : t = 1
  · exact ⟨t,Or.inr (Or.inl h1),fun s hs => H hs⟩
  by_cases hz : (A+u*t)*(B+v*t) < 0
  · by_cases hdeg : c2 u v = 0 ∧ c1 A B u v = 0 ∧ c0 A B u v = 0
    · have HH := (stationary_poly_identically_zero_cases A B u v).1 hdeg
      refine ⟨0,Or.inl rfl,?_⟩
      intro s hs
      rcases HH with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [segScore,overlap,mul_self_nonneg]
    · have hi : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
      have hm := H.isLocalMax (Icc_mem_nhds hi.1 hi.2)
      have hp : u*(B+v*t)^2-v*(A+u*t)^2 = 0 := by
        rcases mul_neg_iff.mp hz with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact quotient_stationary A B u v t hx hy hm
        · have hh := quotient_stationary B A v u t hy hx ((segScore_swap A B u v) ▸ hm)
          linarith only [hh]
      have hnd : c2 u v ≠ 0 ∨ c1 A B u v ≠ 0 ∨ c0 A B u v ≠ 0 := by
        by_contra! H; exact hdeg H
      rw [stationary_poly_identity] at hp
      exact ⟨t,Or.inr (Or.inr ⟨hi,hz,hnd,hp⟩),fun s hs => H hs⟩
  · have hh : segScore A B u v t = 0 := by simp [segScore,overlap,le_of_not_gt hz]
    exact ⟨0,Or.inl rfl,fun s hs => (H hs).trans (hh.symm ▸ seg_nonneg A B u v 0)⟩

#print axioms exact_segment_candidate_max
end
end MAIS_O34Segment
