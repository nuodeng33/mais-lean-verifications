import O53AnchorUniformNeighborhood
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G ι : Type*} [Fintype G] [DecidableEq G] [Mul G] [Fintype ι]

theorem paired_anchor_hit_aggregation :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (q : G → G → G → ℝ) (z : ι → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset ι),
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      (3*s) * wrongSq q ≤ 2*(Fintype.card G : ℝ)^2 *
        ∑ i : ι, ‖weightedMargins q (z i)‖^2 := by
  classical
  obtain ⟨rp,rm,hpos,H⟩ := paired_anchor_neighborhoods (G := G)
  refine ⟨rp,rm,hpos,?_⟩
  intro q z s hp hm hs hcounts hpN hmN
  let f : ι → ℝ := fun i => ‖weightedMargins q (z i)‖^2
  have hf : ∀ i, 0 ≤ f i := fun _ => sq_nonneg _
  choose up hup hupmin using fun a b => (hp a b).exists_min_image f (hcounts a b).1
  choose um hum hummin using fun a b => (hm a b).exists_min_image f (hcounts a b).2.1
  have hneigh := H q (fun a b => z (up a b)) (fun a b => z (um a b))
    (fun a b => ⟨hpN _ _ _ (hup a b), hmN _ _ _ (hum a b)⟩)
  change 3 * wrongSq q ≤ ∑ a : G, ∑ b : G, (f (up a b)+f (um a b)) at hneigh
  have lower (I : Finset ι) (i : ι) (hsI : s ≤ (I.card : ℝ)) (hi : ∀ j ∈ I, f i ≤ f j) :
      s * f i ≤ ∑ j ∈ I, f j := by
    calc
      _ ≤ (I.card : ℝ) * f i := mul_le_mul_of_nonneg_right hsI (hf i)
      _ = ∑ _j ∈ I, f i := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hi
  change _ ≤ _ * ∑ i : ι, f i
  calc
    (3*s)*wrongSq q = s*(3*wrongSq q) := by ring
    _ ≤ s * (∑ a : G, ∑ b : G, (f (up a b)+f (um a b))) :=
      mul_le_mul_of_nonneg_left hneigh hs
    _ ≤ ∑ a : G, ∑ b : G, ((∑ i ∈ hp a b, f i) + (∑ i ∈ hm a b, f i)) := by
      simp only [Finset.mul_sum,mul_add]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (lower _ _ (hcounts a b).2.2.1 (hupmin a b))
        (lower _ _ (hcounts a b).2.2.2 (hummin a b))
    _ ≤ ∑ _a : G, ∑ _b : G, ((∑ i : ι, f i) + (∑ i : ι, f i)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms paired_anchor_hit_aggregation
end
end MAIS.O53
