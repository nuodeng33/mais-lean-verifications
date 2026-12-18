import O34StationaryReverse
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
namespace O34
noncomputable section

/-- A strict gap or a negative active slope produces an actual positive
right-hand cutoff for a single quadratic. No derivative of a maximum. -/
private theorem strict_quad_cutoff (a b c T : ℝ) (ha : a ≤ T)
    (hs : a = T → b < 0) :
    ∃ ε > 0, ∀ h, 0 < h → h < ε → a+b*h+c*h^2 < T := by
  have hc : c ≤ |c| := le_abs_self _
  have hb : b ≤ |b| := le_abs_self _
  have qc : 0 ≤ |c| := abs_nonneg _
  have qb : 0 ≤ |b| := abs_nonneg _
  rcases ha.eq_or_lt with he | he
  · have hbn := hs he
    have hdiv : 0 < -b/(|c|+1) := div_pos (by linarith) (by positivity)
    refine ⟨min 1 (-b/(|c|+1)), lt_min zero_lt_one hdiv, ?_⟩
    intro h hh hε
    have hsmall := (lt_div_iff₀ (show 0 < |c|+1 by positivity)).mp
      (hε.trans_le (min_le_right _ _))
    have hneg : b+c*h < 0 := by nlinarith only [hsmall,mul_le_mul_of_nonneg_right hc hh.le,hh]
    have hf := mul_neg_of_neg_of_pos hneg hh
    nlinarith only [hf,he]
  · have hdiv : 0 < (T-a)/(|b|+|c|+1) := div_pos (sub_pos.mpr he) (by positivity)
    refine ⟨min 1 ((T-a)/(|b|+|c|+1)), lt_min zero_lt_one hdiv, ?_⟩
    intro h hh hε
    have hlt := hε.trans_le (min_le_left _ _)
    have hsq : h^2 ≤ h := by nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hlt.le)]
    have hsmall := (lt_div_iff₀ (show 0 < |b|+|c|+1 by positivity)).mp
      (hε.trans_le (min_le_right _ _))
    nlinarith only [hsmall,mul_le_mul_of_nonneg_right hb hh.le,
      mul_le_mul_of_nonneg_right hc (sq_nonneg h),mul_le_mul_of_nonneg_left hsq qc,hh]

/-- Taking a finite minimum of positive cutoffs preserves a uniform
strict interval for the entire family, including inactive polynomials. -/
theorem finite_strict_quad_cutoff {I : Type*} (s : Finset I) (a b c : I → ℝ) (T : ℝ)
    (ha : ∀ i ∈ s, a i ≤ T) (hs : ∀ i ∈ s, a i = T → b i < 0) :
    ∃ ε > 0, ∀ h, 0 < h → h < ε → ∀ i ∈ s, a i+b i*h+c i*h^2 < T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,Hu⟩ := strict_quad_cutoff (a i) (b i) (c i) T
      (ha i (Finset.mem_insert_self _ _)) (hs i (Finset.mem_insert_self _ _))
    obtain ⟨v,hv,Hv⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro h hh hε j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Hu h hh (hε.trans_le (min_le_left _ _))
    · exact Hv h hh (hε.trans_le (min_le_right _ _)) j hj

theorem cross_exact_step (z : ℝ×ℝ) (p e h : ℝ) :
    crossLinear (p+e*h) z =
      crossLinear p z + (-2*e*stationLinear p z)*h + (e^2*(z.1-z.2))*h^2 := by
  simp only [crossLinear_apply,stationLinear_apply]
  ring

theorem crossing_exists_min {I : Type*} (s : Finset I) (hne : s.Nonempty) (z : I → ℝ×ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Icc (0:ℝ) 1,
      s.sup' hne (fun i => crossLinear p (z i)) ≤ s.sup' hne (fun i => crossLinear q (z i)) := by
  have hc : Continuous (fun p : ℝ => s.sup' hne (fun i => crossLinear p (z i))) :=
    Continuous.finset_sup'_apply hne (fun i _ => by simp only [crossLinear_apply]; fun_prop)
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  exact ⟨p,hp,fun q hq => hmin hq⟩

theorem no_strict_step_at_cross_min {I : Type*} (s : Finset I) (hne : s.Nonempty)
    (z : I → ℝ×ℝ) (p e T : ℝ)
    (hupper : ∀ i ∈ s, crossLinear p (z i) ≤ T)
    (hmin : ∀ q ∈ Set.Icc (0:ℝ) 1, T ≤ s.sup' hne (fun i => crossLinear q (z i)))
    (hroom : ∃ η > 0, ∀ h, 0 < h → h < η → p+e*h ∈ Set.Icc (0:ℝ) 1) :
    ∃ i ∈ s, crossLinear p (z i) = T ∧ 0 ≤ -2*e*stationLinear p (z i) := by
  by_contra! h
  obtain ⟨ε,hε,H⟩ := finite_strict_quad_cutoff s (fun i => crossLinear p (z i))
    (fun i => -2*e*stationLinear p (z i)) (fun i => e^2*((z i).1-(z i).2)) T hupper h
  obtain ⟨η,hη,Hη⟩ := hroom
  let x := min ε η / 2
  have hx : 0 < x := by dsimp [x]; exact div_pos (lt_min hε hη) two_pos
  have hxε : x < ε := by dsimp [x]; linarith [min_le_left ε η]
  have hxη : x < η := by dsimp [x]; linarith [min_le_right ε η]
  have hg : s.sup' hne (fun i => crossLinear (p+e*x) (z i)) < T := by
    apply (Finset.sup'_lt_iff hne).2
    intro i hi
    rw [cross_exact_step]
    exact H x hx hxε i hi
  exact (not_lt_of_ge (hmin _ (Hη x hx hxη))) hg

#print axioms finite_strict_quad_cutoff
#print axioms crossing_exists_min
#print axioms no_strict_step_at_cross_min
end
end O34
