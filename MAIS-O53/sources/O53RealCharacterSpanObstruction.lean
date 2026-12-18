import O53SymmetricClassInterpolation
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace O53
open scoped BigOperators
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

theorem real_character_span_requires_distinct_nontrivial_generators
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1)
    (χ : I → G → ℝ) (triv other : I) (hother : other ≠ triv)
    (htriv : ∀ y, χ triv y = 1)
    (spans : ∀ f : G → ℝ, SymmetricClassFunction f →
        ∃ c : I → ℝ, ∀ y, f y = ∑ i, c i * χ i y) :
    ∃ j : I, j ≠ triv ∧ χ j ≠ χ other := by
  classical
  by_contra no
  push Not at no
  apply no_single_generator_with_constants big g hg (χ other)
  intro f hf
  obtain ⟨c,hc⟩ := spans f hf
  let univ : Finset I := Finset.univ
  refine ⟨c triv, ∑ i ∈ univ.erase triv, c i,?_⟩
  intro y
  rw [hc y]
  have hsum : (∑ i ∈ univ.erase triv, c i * χ i y) =
      (∑ i ∈ univ.erase triv, c i) * χ other y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [no i (Finset.ne_of_mem_erase hi)]
  have full := Finset.sum_erase_add univ (fun i => c i * χ i y)
    (show triv ∈ univ from Finset.mem_univ _)
  change (∑ i ∈ univ, c i * χ i y) = _
  rw [← full,hsum,htriv,mul_one,add_comm]

#print axioms real_character_span_requires_distinct_nontrivial_generators
end O53
