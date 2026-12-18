import O53OriginalPurityFamily
open Set Filter
open scoped Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem paperPure_not_two_orthogonal
    (U V : Submodule ℝ (PhysicalWeights G)) (hUV : V ≤ Uᗮ)
    (δ : ℝ) (hδ : δ < 1/2) (u v w : G → ℝ)
    (hu : paperPure U δ u v w) : ¬ paperPure V δ u v w := by
  intro hv
  have total : blockEnergy U u v w + blockEnergy V u v w ≤ totalEnergy u v w := by
    unfold blockEnergy totalEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let x := centeredTriple u v w j
    change ‖U.starProjection x‖^2 + ‖V.starProjection x‖^2 ≤ ‖x‖^2
    have E := U.norm_sq_eq_add_norm_sq_starProjection x
    have he : V.starProjection (Uᗮ.starProjection x) = V.starProjection x := by
      exact congrArg (fun f : PhysicalWeights G →L[ℝ] PhysicalWeights G => f x) (Submodule.starProjection_comp_starProjection_of_le hUV)
    have le := V.norm_starProjection_apply_le (Uᗮ.starProjection x)
    rw [he] at le
    rw [E]
    gcongr
  have A := (le_div_iff₀ hu.1).mp hu.2
  have B := (le_div_iff₀ hu.1).mp hv.2
  have C := mul_pos (show 0 < 1-2*δ by linarith) hu.1
  nlinarith

theorem original_mixed_fraction_ceiling {I : Type*} [Fintype I] {m : ℕ}
    (U : I → Submodule ℝ (PhysicalWeights G))
    (orth : ∀ i j, i ≠ j → U j ≤ (U i)ᗮ)
    (δ : ℝ) (hδ : δ < 1/2) (hm : 0 < m) (f : Fin m → Neuron G)
    (S : Finset (Fin m)) (p : ℝ) (hp : (m:ℝ)*p/2 ≤ (S.card:ℝ))
    (mix : ∀ k ∈ S, ((f k).u,(f k).v,(f k).w) ∈ mixedOpen U δ) :
    (∑ i, ((paperPureIndices (U i) δ f).card:ℝ)/m) ≤ 1-p/2 := by
  classical
  let A (i : I) := paperPureIndices (U i) δ f
  let B := Finset.univ.biUnion A
  have d : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint A := by
    intro i _ j _ ne
    change Disjoint (A i) (A j)
    rw [Finset.disjoint_left]
    intro k hi hj
    exact paperPure_not_two_orthogonal (U i) (U j) (orth i j ne)
      δ hδ (f k).u (f k).v (f k).w
      ((mem_paperPureIndices (U i) δ f k).mp hi)
      ((mem_paperPureIndices (U j) δ f k).mp hj)
  have dB : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro k hk hB
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hB
    exact (strict_mixed_region_excludes_every_original_purity U δ _ (mix k hk)).2 i
      ((mem_paperPureIndices (U i) δ f k).mp hi)
  have total : S.card+B.card ≤ m := by
    rw [← Finset.card_union_of_disjoint dB]
    simpa using Finset.card_le_univ (S ∪ B)
  have hr : (S.card:ℝ)+(B.card:ℝ) ≤ m := by exact_mod_cast total
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  change (∑ i, ((A i).card:ℝ)/m) ≤ 1-p/2
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion d]
  apply (div_le_iff₀ hm').mpr
  have e : (1-p/2)*(m:ℝ) = (m:ℝ)-(m:ℝ)*p/2 := by ring
  rw [e]
  linarith

#print axioms paperPure_not_two_orthogonal
#print axioms original_mixed_fraction_ceiling
end
end MAIS.O53
