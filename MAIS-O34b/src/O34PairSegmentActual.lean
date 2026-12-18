import O34RadiusTrichotomy
namespace MAIS_O34Segment
open O34 Set
noncomputable section
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩
theorem active_profile_segment_realizes_cost
    (g : Bool → Bool → ℝ) (q : PairParams) (i j : Profile × Profile)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (hlo : stationLinear p (point g q i.1 i.2) ≤ 0)
    (hhi : 0 ≤ stationLinear p (point g q j.1 j.2))
    (hi : crossLinear p (point g q i.1 i.2) = t)
    (hj : crossLinear p (point g q j.1 j.2) = t) :
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      overlap ((1-r) • point g q i.1 i.2+r • point g q j.1 j.2) = t := by
  let u := point g q i.1 i.2
  let v := point g q j.1 j.2
  change stationLinear p u ≤ 0 at hlo
  change 0 ≤ stationLinear p v at hhi
  change crossLinear p u = t at hi
  change crossLinear p v = t at hj
  by_cases hzero : stationLinear p u = 0

  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simpa [u] using (stationary_overlap_exact u hp0 hp1 hzero (hi.symm ▸ ht)).trans hi
  let r := -(stationLinear p u) / (stationLinear p v - stationLinear p u)
  have hden : 0 < stationLinear p v - stationLinear p u := by
    have hn : stationLinear p u < 0 := lt_of_le_of_ne hlo hzero
    linarith
  have hr0 : 0 ≤ r := div_nonneg (neg_nonneg.mpr hlo) hden.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  let z := (1-r) • u+r • v
  have hstat : stationLinear p z = 0 := by
    change stationLinear p ((1-r) • u+r • v) = 0
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    have he : r * (stationLinear p v - stationLinear p u) = -(stationLinear p u) :=
      div_mul_cancel₀ _ hden.ne'
    nlinarith only [he]
  have hval : crossLinear p z = t := by
    change crossLinear p ((1-r) • u+r • v) = t
    rw [map_add,map_smul,map_smul,hi,hj]
    simp only [smul_eq_mul]
    ring
  exact ⟨r,⟨hr0,hr1⟩,(stationary_overlap_exact z hp0 hp1 hstat (hval.symm ▸ ht)).trans hval⟩

private theorem crossing_stationary_segment (g : Bool → Bool → ℝ) (q : PairParams)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ (p t : ℝ), 0 < p ∧ p < 1 ∧ 0 ≤ t ∧
      (∀ i j, crossLinear p (point g q i j) ≤ t) ∧
      ∃ (i j : Prof) (r : ℝ), r ∈ Set.Icc (0:ℝ) 1 ∧
        overlap ((1-r) • point g q i.1 i.2+r • point g q j.1 j.2) = t := by
  classical
  let S : Finset (Profile × Profile) := Finset.univ
  have hS : S.Nonempty := ⟨(.hard0,.hard0),Finset.mem_univ _⟩
  let z := fun i : Profile × Profile => point g q i.1 i.2
  obtain ⟨p,hp,hmin⟩ := crossing_exists_min S hS z
  let t := S.sup' hS (fun i => crossLinear p (z i))
  have hupper (i : Profile × Profile) : crossLinear p (z i) ≤ t := by
    have hi : i ∈ S := Finset.mem_univ i
    exact Finset.le_sup' (fun j => crossLinear p (z j)) hi
  have hw (x y : Bool) : crossLinear p (g x y,g x y) ≤ t := by
    cases x <;> cases y
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard0,.hard0)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard0,.hard1)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard1,.hard0)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard1,.hard1)
  have ht : 0 ≤ t := by
    by_cases H : p^2 ≤ (1-p)^2
    · obtain ⟨x,y,hxy⟩ := hplus
      have hh := hw x y
      rw [crossLinear_apply] at hh
      exact (show 0 ≤ (1-p)^2*g x y - p^2*g x y by
        nlinarith only [mul_nonneg (sub_nonneg.mpr H) hxy.le]).trans hh
    · obtain ⟨x,y,hxy⟩ := hminus
      have hh := hw x y
      rw [crossLinear_apply] at hh
      exact (show 0 ≤ (1-p)^2*g x y - p^2*g x y by
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (lt_of_not_ge H).le) hxy.le]).trans hh
  have hp0 := hp.1
  have hp1 := hp.2
  have roomR (h : p < 1) : ∃ η > 0, ∀ d, 0 < d → d < η → p+1*d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨1-p,by linarith,?_⟩
    intro d hd hh
    exact ⟨by linarith,by linarith⟩
  have roomL (h : 0 < p) : ∃ η > 0, ∀ d, 0 < d → d < η → p+(-1)*d ∈ Set.Icc (0:ℝ) 1 := by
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
    obtain ⟨x,y,hxy⟩ := hplus
    have hh := hw x y
    rw [ep] at hi hs hh
    simp at hi hs hh
    linarith
  have h1 : p < 1 := by
    by_contra! hn
    have ep : p = 1 := le_antisymm hp1 hn
    obtain ⟨i,_,hi,hs⟩ := actL (by linarith)
    obtain ⟨x,y,hxy⟩ := hminus
    have hh := hw x y
    rw [ep] at hi hs hh
    simp at hi hs hh
    linarith
  obtain ⟨i,_,hi,his⟩ := actR h1
  obtain ⟨j,_,hj,hjs⟩ := actL h0
  refine ⟨p,t,h0,h1,ht,fun i j => hupper (i,j),?_⟩
  obtain ⟨r,hr,he⟩ := active_profile_segment_realizes_cost g q i j h0 h1 ht
    (by linarith) (by linarith) hi hj
  exact ⟨i,j,r,hr,he⟩

private theorem swap_overlap (z : ℝ×ℝ) : overlap z.swap = overlap z := by
  simp only [overlap,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm z.2 z.1,add_comm |z.2| |z.1|]

private theorem on_actual_segment_bdd (g : Bool → Bool → ℝ) (q : PairParams) :
    BddAbove (overlap '' convexHull ℝ (profilePairs g q)) :=
  ((Set.finite_range _).isCompact_convexHull.image overlap_continuous).bddAbove

def pointOnSegment (g : Bool → Bool → ℝ) (q : PairParams) (i j : Prof) (r : ℝ) : ℝ×ℝ :=
  (1-r) • point g q i.1 i.2+r • point g q j.1 j.2

theorem actual_segment_le_regret (g : Bool → Bool → ℝ) (q : PairParams) (i j : Prof) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    overlap (pointOnSegment g q i j r) ≤ regretD g q := by
  have hi : point g q i.1 i.2 ∈ convexHull ℝ (profilePairs g q) :=
    subset_convexHull ℝ _ ⟨i,rfl⟩
  have hj : point g q j.1 j.2 ∈ convexHull ℝ (profilePairs g q) :=
    subset_convexHull ℝ _ ⟨j,rfl⟩
  have hC := (convex_convexHull ℝ (profilePairs g q)) hi hj (sub_nonneg.mpr hr.2) hr.1
    (show 1-r+r=1 by ring)
  exact le_csSup (on_actual_segment_bdd g q) ⟨_,hC,rfl⟩

/-- Original family's exact line-segment reduction. The hard-profile signs
are precisely the original utility condition. Diagonal and repeated
points are allowed; strict positivity of the optimum is not assumed. -/
theorem actual_two_profile_attains_regret (g : Bool → Bool → ℝ) (q : PairParams)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ (i j : Prof) (r : ℝ), r ∈ Icc (0:ℝ) 1 ∧ overlap (pointOnSegment g q i j r) = regretD g q := by
  obtain ⟨p,t,_,_,ht,Hp,i,j,s,hs,Hs⟩ := crossing_stationary_segment g q hplus hminus
  obtain ⟨x,y,hxy⟩ := hplus
  obtain ⟨u,v,huv⟩ := hminus
  obtain ⟨p',t',_,_,ht',Hp',k,l,r,hr,Hr⟩ := crossing_stationary_segment (flipTable g) (mirror q)
    ⟨y,x,hxy⟩ ⟨v,u,huv⟩
  have hm : overlap (pointOnSegment g q (profSwap k) (profSwap l) r) = t' := by
    have he : pointOnSegment (flipTable g) (mirror q) k l r =
        (pointOnSegment g q (profSwap k) (profSwap l) r).swap := by rfl
    change overlap (pointOnSegment (flipTable g) (mirror q) k l r) = t' at Hr
    rw [he,swap_overlap] at Hr
    exact Hr
  have H : regretD g q ≤ max t t' := by
    apply regretD_le_of_cross_epigraph g q p p' _ (ht.trans (le_max_left _ _))
    intro a b
    refine ⟨(Hp a b).trans (le_max_left _ _),?_⟩
    have hh := Hp' b a
    rw [mirror_point] at hh
    exact hh.trans (le_max_right _ _)
  by_cases hb : t ≤ t'
  · refine ⟨profSwap k,profSwap l,r,hr,le_antisymm (actual_segment_le_regret g q _ _ hr) ?_⟩
    rw [hm]
    simpa only [max_eq_right hb] using H
  · refine ⟨i,j,s,hs,le_antisymm (actual_segment_le_regret g q _ _ hs) ?_⟩
    change overlap (pointOnSegment g q i j s) = t at Hs
    rw [Hs]
    simpa only [max_eq_left (le_of_not_ge hb)] using H

#print axioms actual_segment_le_regret
#print axioms actual_two_profile_attains_regret
end
end MAIS_O34Segment
