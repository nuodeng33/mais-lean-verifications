import O53PairedAnchor
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

theorem paired_anchor_pair_bound (q : G → G → G → ℝ) (a b : G) :
    16 * (∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2) ≤
      2 * (‖weightedMargins q (pairedAnchor a b 1)‖^2 +
        ‖weightedMargins q (pairedAnchor a b (-1))‖^2) := by
  let u := weightedMargins q (pairedAnchor a b 1)
  let v := weightedMargins q (pairedAnchor a b (-1))
  change _ ≤ 2 * (‖u‖^2 + ‖v‖^2)
  have hcoord : ∀ c ∈ Finset.univ.erase (a*b),
      16 * (q a b c)^2 = ((u-v) ((2 : Fin 3),c))^2 := by
    intro c hc
    have H := paired_anchor_coordinate q a b c (Finset.ne_of_mem_erase hc)
    change (u-v) ((2 : Fin 3),c) = _ at H
    rw [H]; ring
  calc
    16 * (∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2)
      = ∑ c ∈ Finset.univ.erase (a*b), ((u-v) ((2 : Fin 3),c))^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hcoord
    _ ≤ ∑ c : G, ((u-v) ((2 : Fin 3),c))^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ‖u-v‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
      exact Finset.single_le_sum (fun (i : Fin 3) _ => Finset.sum_nonneg
        (fun (c : G) _ => sq_nonneg ((u-v) (i,c)))) (Finset.mem_univ (2 : Fin 3))
    _ ≤ _ := by
      have H := sq_le_sq₀ (norm_nonneg (u-v)) (add_nonneg (norm_nonneg u) (norm_nonneg v)) |>.mpr
        (norm_sub_le u v)
      nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem paired_anchor_uniform_gram (q : G → G → G → ℝ) :
    8 * (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2) ≤
      ∑ a : G, ∑ b : G, (‖weightedMargins q (pairedAnchor a b 1)‖^2 +
        ‖weightedMargins q (pairedAnchor a b (-1))‖^2) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  simp only [← Finset.mul_sum]
  linarith [paired_anchor_pair_bound q a b]

#print axioms paired_anchor_uniform_gram
end
end MAIS.O53
