import O34EpigraphWeak
namespace O34
noncomputable section

def stationLinear (p : ℝ) : (ℝ×ℝ) →ₗ[ℝ] ℝ :=
  (1-p) • LinearMap.fst ℝ ℝ ℝ + p • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem stationLinear_apply (p : ℝ) (z : ℝ×ℝ) :
    stationLinear p z = (1-p)*z.1+p*z.2 := rfl

theorem stationary_overlap_exact (z : ℝ×ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hstation : stationLinear p z = 0) (hcost : 0 ≤ crossLinear p z) :
    overlap z = crossLinear p z := by
  rw [stationLinear_apply] at hstation
  rw [crossLinear_apply] at hcost ⊢
  have h₁ : (1-p)^2*z.1-p^2*z.2 = (1-p)*z.1 := by
    nlinarith only [congrArg (fun t : ℝ => p*t) hstation]
  have h₂ : (1-p)^2*z.1-p^2*z.2 = -(p*z.2) := by
    nlinarith only [congrArg (fun t : ℝ => (1-p)*t) hstation]
  have hx : 0 ≤ z.1 := by
    by_contra! hh
    rw [h₁] at hcost
    exact (not_lt_of_ge hcost) (mul_neg_of_pos_of_neg (sub_pos.mpr hp1) hh)
  have hy : z.2 ≤ 0 := by
    by_contra! hh
    rw [h₂] at hcost
    exact (not_lt_of_ge hcost) (neg_neg_of_pos (mul_pos hp0 hh))
  by_cases hx0 : z.1 = 0
  · rw [h₁]; simp [overlap,hx0]
  by_cases hy0 : z.2 = 0
  · rw [h₂]; simp [overlap,hy0]
  have hx' : 0 < z.1 := lt_of_le_of_ne hx (Ne.symm hx0)
  have hy' : z.2 < 0 := lt_of_le_of_ne hy hy0
  have hn : z.1*z.2 < 0 := mul_neg_of_pos_of_neg hx' hy'
  unfold overlap
  rw [if_neg (not_le.mpr hn),abs_of_neg hn,abs_of_nonneg hx,abs_of_nonpos hy,h₁]
  apply (div_eq_iff (show z.1 + -z.2 ≠ 0 by linarith)).2
  nlinarith only [congrArg (fun t : ℝ => z.1*t) hstation]

/-- From two active original profile points bracketing zero stationarity,
the cost is realized by a concrete mixture in the original hull. -/
theorem active_profile_stationary_realizes_cost
    (g : Bool → Bool → ℝ) (q : PairParams) (i j : Profile × Profile)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (hlo : stationLinear p (point g q i.1 i.2) ≤ 0)
    (hhi : 0 ≤ stationLinear p (point g q j.1 j.2))
    (hi : crossLinear p (point g q i.1 i.2) = t)
    (hj : crossLinear p (point g q j.1 j.2) = t) :
    t ∈ overlap '' convexHull ℝ (profilePairs g q) := by
  let u := point g q i.1 i.2
  let v := point g q j.1 j.2
  have hu : u ∈ convexHull ℝ (profilePairs g q) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hv : v ∈ convexHull ℝ (profilePairs g q) := subset_convexHull ℝ _ ⟨j,rfl⟩
  change stationLinear p u ≤ 0 at hlo
  change 0 ≤ stationLinear p v at hhi
  change crossLinear p u = t at hi
  change crossLinear p v = t at hj
  by_cases hzero : stationLinear p u = 0
  · exact ⟨u,hu,(stationary_overlap_exact u hp0 hp1 hzero (hi.symm ▸ ht)).trans hi⟩
  let r := -(stationLinear p u) / (stationLinear p v - stationLinear p u)
  have hden : 0 < stationLinear p v - stationLinear p u := by
    have hn : stationLinear p u < 0 := lt_of_le_of_ne hlo hzero
    linarith
  have hr0 : 0 ≤ r := div_nonneg (neg_nonneg.mpr hlo) hden.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  let z := (1-r) • u+r • v
  have hz : z ∈ convexHull ℝ (profilePairs g q) :=
    (convex_convexHull ℝ _) hu hv (sub_nonneg.mpr hr1) hr0 (by ring)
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
  exact ⟨z,hz,(stationary_overlap_exact z hp0 hp1 hstat (hval.symm ▸ ht)).trans hval⟩

#print axioms stationary_overlap_exact
#print axioms active_profile_stationary_realizes_cost
end
end O34
