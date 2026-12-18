import O34SaturationEndpoint
import Mathlib.Data.Real.Sqrt
namespace O34
noncomputable section

/-- PDF Lemma 10.5: eliminate both nonnegative dual sign multipliers
inside one orientation's exact 16-profile epigraph. The two shared-sign
anchors are literal hard-hard coordinates of the original transforms. -/
theorem thm105_remove_multipliers
    (g : Bool → Bool → ℝ) (q : PairParams) (p α β t : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (H : ∀ i j, ((1-p)^2+α)*forward g q.a q.u i j -
      (p^2+β)*reverse g q.b q.v i j ≤ t) :
    ∃ p' ∈ Set.Icc (0:ℝ) 1, ∀ i j,
      (1-p')^2*forward g q.a q.u i j - p'^2*reverse g q.b q.v i j ≤ t := by
  let A := (1-p)^2+α
  let B := p^2+β
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) ha
  have hB : 0 ≤ B := add_nonneg (sq_nonneg _) hb
  have anchors (x y : Bool) : (A-B)*g x y ≤ t := by
    cases x <;> cases y
    · convert H .hard0 .hard0 using 1 <;> simp [A,B,forward,reverse,rootWeight,response] <;> ring
    · convert H .hard0 .hard1 using 1 <;> simp [A,B,forward,reverse,rootWeight,response] <;> ring
    · convert H .hard1 .hard0 using 1 <;> simp [A,B,forward,reverse,rootWeight,response] <;> ring
    · convert H .hard1 .hard1 using 1 <;> simp [A,B,forward,reverse,rootWeight,response] <;> ring
  have ht : 0 ≤ t := by
    by_cases h : B ≤ A
    · obtain ⟨x,y,hh⟩ := hplus
      exact (mul_nonneg (sub_nonneg.mpr h) hh.le).trans (anchors x y)
    · obtain ⟨x,y,hh⟩ := hminus
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith) hh.le).trans (anchors x y)
  have hsa := Real.sqrt_nonneg A
  have hsb := Real.sqrt_nonneg B
  have hp0 := hp.1
  have hp1 := hp.2
  have hAc : 1-p ≤ Real.sqrt A := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hp1)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right ha)
  have hBc : p ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq hp0]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hb)
  let R := Real.sqrt A + Real.sqrt B
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hr : 0 < R := by linarith
  let P := Real.sqrt B/R
  have hP : P ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hsb hr.le,(div_le_iff₀ hr).2 ?_⟩
    dsimp [R]
    linarith
  have hq : 1-P = Real.sqrt A/R := by
    dsimp [P]
    field_simp [hr.ne']
    simp [R]
  refine ⟨P,hP,?_⟩
  intro i j
  have he := H i j
  change A*forward g q.a q.u i j - B*reverse g q.b q.v i j ≤ t at he
  rw [hq, div_pow, Real.sq_sqrt hA]
  change A/R^2*forward g q.a q.u i j - (Real.sqrt B/R)^2*reverse g q.b q.v i j ≤ t
  rw [div_pow, Real.sq_sqrt hB]
  have hident :
      A/R^2*forward g q.a q.u i j - B/R^2*reverse g q.b q.v i j =
        (A*forward g q.a q.u i j - B*reverse g q.b q.v i j)/R^2 := by ring
  rw [hident]
  apply (div_le_iff₀ (pow_pos hr 2)).2
  have hR2 : 1 ≤ R^2 := by nlinarith
  calc
    _ ≤ t := he
    _ ≤ t*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left hR2 ht]

#print axioms thm105_remove_multipliers
end
end O34
