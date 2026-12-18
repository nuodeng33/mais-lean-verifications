import O53RealCharacterSpanObstruction
import Mathlib.Basic.Complex.Basic

namespace O53
open scoped BigOperators
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

omit [Fintype I] in
private theorem re_sum (s : Finset I) (a : I → ℂ) :
    (∑ i ∈ s, a i).re = ∑ i ∈ s, (a i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, Complex.add_re, ih]

/-- Exact real span descent, not an assumption that a complex expansion has
real coefficients: inversion kills the imaginary-coefficient contribution. -/
theorem real_span_from_complex_class_expansion
    (χ : I → G → ℂ)
    (hinv : ∀ i g, χ i g⁻¹ = star (χ i g))
    (f : G → ℝ) (hf : SymmetricClassFunction f) (c : I → ℂ)
    (hc : ∀ y, (f y : ℂ) = ∑ i, c i * χ i y) :
    ∀ y, f y = ∑ i, (c i).re * (χ i y).re := by
  intro y
  have h₀ := congrArg Complex.re (hc y)
  have h₁ := congrArg Complex.re (hc y⁻¹)
  simp only [Complex.ofReal_re, re_sum] at h₀ h₁
  rw [hf.2 y] at h₁
  have hs := congrArg₂ (· + ·) h₀ h₁
  rw [← Finset.sum_add_distrib] at hs
  have ht : (∑ i : I, ((c i * χ i y).re + (c i * χ i y⁻¹).re)) =
      ∑ i : I, 2 * ((c i).re * (χ i y).re) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [hinv, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [ht, ← Finset.mul_sum] at hs
  rw [← two_mul] at hs
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) hs

theorem complex_spanning_characters_require_two_nontrivial_real_parts
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1)
    (χ : I → G → ℂ) (triv other : I) (hne : other ≠ triv)
    (htriv : ∀ y, χ triv y = 1)
    (hinv : ∀ i y, χ i y⁻¹ = star (χ i y))
    (spans : ∀ f : G → ℝ, SymmetricClassFunction f →
        ∃ c : I → ℂ, ∀ y, (f y : ℂ) = ∑ i, c i * χ i y) :
    ∃ j : I, j ≠ triv ∧ (fun y => (χ j y).re) ≠ (fun y => (χ other y).re) := by
  apply real_character_span_requires_distinct_nontrivial_generators big g hg
    (fun i y => (χ i y).re) triv other hne
  · intro y
    simp [htriv]
  · intro f hf
    obtain ⟨c, hc⟩ := spans f hf
    exact ⟨fun i => (c i).re, real_span_from_complex_class_expansion χ hinv f hf c hc⟩

#print axioms real_span_from_complex_class_expansion
#print axioms complex_spanning_characters_require_two_nontrivial_real_parts
end O53
