import O34SegmentAlgebraic
import O34DegreeFour

namespace MAIS_O34Segment
open O34 Set
noncomputable section

private theorem segment_affine {I : Type*} (v w : I → ℝ) (i j : I) (t : ℝ) :
    segScore (v i) (w i) (v j-v i) (w j-w i) t =
      overlap ((1-t) • (v i,w i)+t • (v j,w j)) := by
  unfold segScore
  congr 1
  ext <;> change _ + (_-_) * t = (1-t)*_+t*_ <;> ring

/-- Prop.6.1 and Cor.6.2 together: exactly the ordered list of 136
segments suffices, with a certified maximum over at most four points per segment. -/
theorem exact_ordered_136_segment_max (v w : Fin 16 → ℝ) :
    ∃ ij ∈ orderedProfilePairs, ∃ t ∈ candidateSet (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1),
      segScore (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1) t = finitePairGauge v w ∧
      ∀ ab ∈ orderedProfilePairs, ∀ r ∈ candidateSet (v ab.1) (w ab.1) (v ab.2-v ab.1) (w ab.2-w ab.1),
        segScore (v ab.1) (w ab.1) (v ab.2-v ab.1) (w ab.2-w ab.1) r ≤ finitePairGauge v w := by
  let C := convexHull ℝ (range (fun i => (v i,w i)))
  have HC : IsCompact C := (Set.finite_range _).isCompact_convexHull
  have hbound (i j : Fin 16) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      segScore (v i) (w i) (v j-v i) (w j-w i) r ≤ finitePairGauge v w := by
    rw [segment_affine]
    have Hc : Convex ℝ C := convex_convexHull ℝ _
    have hi : (v i,w i) ∈ C := subset_convexHull ℝ _ ⟨i,rfl⟩
    have hj : (v j,w j) ∈ C := subset_convexHull ℝ _ ⟨j,rfl⟩
    have h := Hc hi hj (sub_nonneg.mpr hr.2) hr.1 (by ring : 1-r+r=1)
    exact le_csSup (HC.image overlap_continuous).bddAbove ⟨_,h,rfl⟩
  have hmem {A B u v r : ℝ} (hr : r ∈ candidateSet A B u v) : r ∈ Icc (0:ℝ) 1 := by
    rcases (mem_candidateSet A B u v r).1 hr with rfl | rfl | ⟨h,_,_,_⟩
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨h.1.le,h.2.le⟩
  have Hfinal (i j : Fin 16) (hij : i ≤ j) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
      (he : segScore (v i) (w i) (v j-v i) (w j-w i) r = finitePairGauge v w) :
      ∃ ij ∈ orderedProfilePairs, ∃ t ∈ candidateSet (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1),
      segScore (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1) t = finitePairGauge v w := by
    obtain ⟨_,t,ht,hmax⟩ := exact_finite_segment (v i) (w i) (v j-v i) (w j-w i)
    refine ⟨(i,j),?_,t,ht,(hbound i j t (hmem ht)).antisymm (he ▸ hmax r hr)⟩
    simp [orderedProfilePairs,hij]
  have hwitness := general_two_profile_attains_regret v w
  obtain ⟨i,j,r,hr,he⟩ := hwitness
  have hW :
      ∀ ab ∈ orderedProfilePairs, ∀ r ∈ candidateSet (v ab.1) (w ab.1) (v ab.2-v ab.1) (w ab.2-w ab.1),
        segScore (v ab.1) (w ab.1) (v ab.2-v ab.1) (w ab.2-w ab.1) r ≤ finitePairGauge v w :=
    fun ab _ r hb => hbound ab.1 ab.2 r (hmem hb)
  have ho :
      ∃ ij ∈ orderedProfilePairs, ∃ t ∈ candidateSet (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1),
        segScore (v ij.1) (w ij.1) (v ij.2-v ij.1) (w ij.2-w ij.1) t = finitePairGauge v w := by
    by_cases h : i ≤ j
    · exact Hfinal i j h r hr ((segment_affine v w i j r).trans he)
    · have hrev : 1-r ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.2],by linarith [hr.1]⟩
      apply Hfinal j i (le_of_not_ge h) (1-r) hrev
      rw [segment_affine,show 1-(1-r)=r by ring,add_comm]
      exact he
  obtain ⟨ij,hij,t,ht,hval⟩ := ho
  exact ⟨ij,hij,t,ht,hval,hW⟩

/-- With the seven variables fixed, the two profile LHS expressions are linear
in utility; subtracting them from t gives the printed affine inequalities. -/
theorem profile_residuals_linear_utility (g h : Bool → Bool → ℝ) (r s l : ℝ)
    (i j : Profile) (z : Seven) :
    leftForm (fun x y => r*g x y+s*h x y) l i j z =
      r*leftForm g l i j z+s*leftForm h l i j z ∧
    rightForm (fun x y => r*g x y+s*h x y) l i j z =
      r*rightForm g l i j z+s*rightForm h l i j z := by
  cases i <;> cases j <;> constructor <;>
    simp [leftForm,rightForm,point,midPair,midTable,forward,reverse,rootWeight,response] <;> ring

#print axioms exact_ordered_136_segment_max
#print axioms profile_residuals_linear_utility
end
end MAIS_O34Segment
