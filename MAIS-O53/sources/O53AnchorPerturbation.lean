import O53PairedAnchorGram
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

private theorem norm_step {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ‖x‖^2 ≤ 2 * (‖y‖^2 + ‖x-y‖^2) := by
  have H : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    have e : y + (x-y) = x := by abel
    simpa only [e] using norm_add_le y (x-y)
  have hs := (sq_le_sq₀ (norm_nonneg x)
    (add_nonneg (norm_nonneg y) (norm_nonneg (x-y)))).mpr H
  nlinarith [sq_nonneg (‖y‖-‖x-y‖)]

/-- Perturbation allowance for the actual physical margin gradients. No
positivity of weights, independence, or trajectory estimate is used. -/
theorem paired_anchor_perturbed_gram (q : G → G → G → ℝ)
    (zp zm : G → G → JointPhysicalRaw G)
    (herror : (∑ a : G, ∑ b : G,
      (‖weightedMargins q (pairedAnchor a b 1) - weightedMargins q (zp a b)‖^2
      + ‖weightedMargins q (pairedAnchor a b (-1)) - weightedMargins q (zm a b)‖^2))
      ≤ ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2) :
    3 * (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2) ≤
      ∑ a : G, ∑ b : G, (‖weightedMargins q (zp a b)‖^2
        + ‖weightedMargins q (zm a b)‖^2) := by
  have h := paired_anchor_uniform_gram q
  have H : (∑ a : G, ∑ b : G, (‖weightedMargins q (pairedAnchor a b 1)‖^2 +
      ‖weightedMargins q (pairedAnchor a b (-1))‖^2)) ≤
      ∑ a : G, ∑ b : G, (2 * (‖weightedMargins q (zp a b)‖^2
        + ‖weightedMargins q (zm a b)‖^2) + 2 *
      (‖weightedMargins q (pairedAnchor a b 1) - weightedMargins q (zp a b)‖^2
      + ‖weightedMargins q (pairedAnchor a b (-1)) - weightedMargins q (zm a b)‖^2)) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    linarith [norm_step (weightedMargins q (pairedAnchor a b 1)) (weightedMargins q (zp a b)),
      norm_step (weightedMargins q (pairedAnchor a b (-1))) (weightedMargins q (zm a b))]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  -- Reassociate the four scalar finite sums without changing their domains.
  simp only [Finset.sum_add_distrib] at H herror h ⊢
  linarith

#print axioms paired_anchor_perturbed_gram
end
end MAIS.O53
