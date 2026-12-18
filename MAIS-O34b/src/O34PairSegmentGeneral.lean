import O34SegmentDegenerate
namespace MAIS_O34Segment
open O34 Set
noncomputable section

private theorem segment_mem {I : Type*} (z : I → ℝ×ℝ) (i j : I) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r) • z i+r • z j ∈ convexHull ℝ (range z) :=
  (convex_convexHull ℝ (range z)) (subset_convexHull ℝ _ ⟨i,rfl⟩)
    (subset_convexHull ℝ _ ⟨j,rfl⟩) (sub_nonneg.mpr hr.2) hr.1 (by ring)

private theorem isolated_cross_bound (x y p : ℝ) (hx : 0 < x) (hy : y < 0) :
    overlap (x,y) ≤ crossLinear p (x,y) := by
  have hneg := mul_neg_of_pos_of_neg hx hy
  unfold overlap
  simp only [Prod.fst,Prod.snd,not_le.mpr hneg,if_false,abs_of_neg hneg,abs_of_pos hx,abs_of_neg hy,
    crossLinear_apply]
  apply (div_le_iff₀ (show 0 < x + -y by linarith)).2
  nlinarith only [sq_nonneg ((1-p)*x+p*y)]

private theorem active_general_segment {I : Type*} (z : I → ℝ×ℝ) (i j : I)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (hlo : stationLinear p (z i) ≤ 0) (hhi : 0 ≤ stationLinear p (z j))
    (hi : crossLinear p (z i) = t) (hj : crossLinear p (z j) = t) :
    ∃ r ∈ Icc (0:ℝ) 1, overlap ((1-r) • z i+r • z j) = t := by
  by_cases hzero : stationLinear p (z i) = 0
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simpa using (stationary_overlap_exact (z i) hp0 hp1 hzero (hi.symm ▸ ht)).trans hi
  let r := -(stationLinear p (z i))/(stationLinear p (z j)-stationLinear p (z i))
  have hden : 0 < stationLinear p (z j)-stationLinear p (z i) := by
    have hn := lt_of_le_of_ne hlo hzero
    linarith
  have hr0 : 0 ≤ r := div_nonneg (neg_nonneg.mpr hlo) hden.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  let w := (1-r) • z i+r • z j
  have hs : stationLinear p w = 0 := by
    change stationLinear p ((1-r) • z i+r • z j) = 0
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    have he : r*(stationLinear p (z j)-stationLinear p (z i)) = -(stationLinear p (z i)) :=
      div_mul_cancel₀ _ hden.ne'
    nlinarith only [he]
  have hv : crossLinear p w = t := by
    change crossLinear p ((1-r) • z i+r • z j) = t
    rw [map_add,map_smul,map_smul,hi,hj]
    simp only [smul_eq_mul]
    ring
  exact ⟨r,⟨hr0,hr1⟩,(stationary_overlap_exact w hp0 hp1 hs (hv.symm ▸ ht)).trans hv⟩

private theorem positive_cross_has_segment {I : Type*} [Fintype I] [Nonempty I]
    (z : I → ℝ×ℝ) (w : ℝ×ℝ) (hw : w ∈ convexHull ℝ (range z))
    (hw₁ : 0 < w.1) (hw₂ : w.2 < 0) :
    ∃ i j r, r ∈ Icc (0:ℝ) 1 ∧ overlap w ≤ overlap ((1-r) • z i+r • z j) := by
  classical
  let S : Finset I := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  obtain ⟨p,hp,hmin⟩ := crossing_exists_min S hS z
  let t := S.sup' hS (fun i => crossLinear p (z i))
  have hupper (i : I) : crossLinear p (z i) ≤ t := by
    have hi : i ∈ S := Finset.mem_univ i
    exact Finset.le_sup' (fun j => crossLinear p (z j)) hi
  have hwt : crossLinear p w ≤ t := by
    have hsub : convexHull ℝ (range z) ⊆ (crossLinear p) ⁻¹' Iic t :=
      convexHull_min (by rintro _ ⟨i,rfl⟩; exact hupper i)
        ((convex_Iic t).linear_preimage (crossLinear p))
    exact hsub hw
  have hpsi : overlap w ≤ t := by
    cases w with
    | mk x y => exact (isolated_cross_bound x y p hw₁ hw₂).trans hwt
  have hpos : 0 < overlap w := by
    rcases w with ⟨x,y⟩
    have hh := mul_neg_of_pos_of_neg hw₁ hw₂
    change overlap (x,y) > 0
    simp only [overlap,not_le.mpr hh,if_false,Prod.fst,Prod.snd]
    exact div_pos (abs_pos.mpr hh.ne) (add_pos_of_pos_of_nonneg (abs_pos.mpr hw₁.ne') (abs_nonneg _))
  have ht := hpos.trans_le hpsi
  have hp0 := hp.1
  have hp1 := hp.2
  have roomR (h : p < 1) : ∃ η > 0, ∀ d, 0 < d → d < η → p+1*d ∈ Icc (0:ℝ) 1 := by
    refine ⟨1-p,by linarith,?_⟩
    intro d hd hh
    exact ⟨by linarith,by linarith⟩
  have roomL (h : 0 < p) : ∃ η > 0, ∀ d, 0 < d → d < η → p+(-1)*d ∈ Icc (0:ℝ) 1 := by
    refine ⟨p,h,?_⟩
    intro d hd hh
    exact ⟨by linarith,by linarith⟩
  have actR (h : p < 1) := no_strict_step_at_cross_min S hS z p 1 t
    (fun i _ => hupper i) hmin (roomR h)
  have actL (h : 0 < p) := no_strict_step_at_cross_min S hS z p (-1) t
    (fun i _ => hupper i) hmin (roomL h)
  have h0 : 0 < p := by
    by_contra! hn
    have ep : p = 0 := le_antisymm hn hp0
    obtain ⟨i,_,hi,hs⟩ := actR (by linarith)
    rw [ep] at hi hs
    simp at hi hs
    linarith
  have h1 : p < 1 := by
    by_contra! hn
    have ep : p = 1 := le_antisymm hp1 hn
    obtain ⟨i,_,hi,hs⟩ := actL (by linarith)
    rw [ep] at hi hs
    simp at hi hs
    linarith
  obtain ⟨i,_,hi,his⟩ := actR h1
  obtain ⟨j,_,hj,hjs⟩ := actL h0
  obtain ⟨r,hr,he⟩ := active_general_segment z i j h0 h1 ht.le
    (by linarith) (by linarith) hi hj
  exact ⟨i,j,r,hr,hpsi.trans he.ge⟩

theorem general_two_profile_attains_regret {I : Type*} [Fintype I] [Nonempty I] (v w : I → ℝ) :
    ∃ i j r, r ∈ Icc (0:ℝ) 1 ∧
      overlap ((1-r) • (v i,w i)+r • (v j,w j)) = finitePairGauge v w := by
  let z := fun i => (v i,w i)
  obtain ⟨a,ha,hval⟩ := finite_pair_gauge_attains v w
  have H (i j : I) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      overlap ((1-r) • z i+r • z j) ≤ finitePairGauge v w :=
    le_csSup (((Set.finite_range z).isCompact_convexHull.image overlap_continuous).bddAbove)
      ⟨_,segment_mem z i j hr,rfl⟩
  by_cases hcross : a.1*a.2 < 0
  · rcases mul_neg_iff.mp hcross with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · obtain ⟨i,j,r,hr,he⟩ := positive_cross_has_segment z a ha h1 h2
      exact ⟨i,j,r,hr,le_antisymm (H i j r hr) (hval.symm.le.trans he)⟩
    · let E := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
      have hE : E '' convexHull ℝ (range z) = convexHull ℝ (range (fun i => (z i).swap)) := by
        rw [E.image_convexHull,← Set.range_comp]
        rfl
      have hm : a.swap ∈ convexHull ℝ (range fun i => (z i).swap) := by rw [← hE]; exact ⟨a,ha,rfl⟩
      obtain ⟨i,j,r,hr,he⟩ := positive_cross_has_segment (fun i => (z i).swap) a.swap hm h2 h1
      have swap_cost (u : ℝ×ℝ) : overlap u.swap = overlap u := by
        simp only [overlap,Prod.fst_swap,Prod.snd_swap]
        rw [mul_comm u.2 u.1,add_comm |u.2| |u.1|]
      change overlap a.swap ≤ overlap (((1-r) • z i+r • z j).swap) at he
      rw [swap_cost,swap_cost] at he
      exact ⟨i,j,r,hr,le_antisymm (H i j r hr) (hval.symm.le.trans he)⟩
  · have ha0 : finitePairGauge v w = 0 := by
      rw [← hval]
      simp [overlap,le_of_not_gt hcross]
    obtain ⟨i⟩ := ‹Nonempty I›
    have hr : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    refine ⟨i,i,0,hr,le_antisymm (H i i 0 hr) ?_⟩
    rw [ha0]
    unfold overlap
    split
    · rfl
    · positivity

#print axioms general_two_profile_attains_regret
end
end MAIS_O34Segment
