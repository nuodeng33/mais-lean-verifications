import O53PhysicalMovementRoom

namespace MAIS.O53
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {G : Type*} [Group G] [Fintype G] {I : Type*} [DecidableEq I]

private def rawMix (a b : ℝ) (x y : PhysicalWeights G) : G → ℝ :=
  fun g => a*x g + b*y g

private theorem center_rawMix (a b : ℝ) (x y : PhysicalWeights G)
    (hx : ∑ g, x g = 0) (hy : ∑ g, y g = 0) :
    centerWeight (rawMix a b x y) = a • x + b • y := by
  ext g
  change (a*x g+b*y g) - (∑ z, (a*x z+b*y z)) / (Fintype.card G : ℝ) = a*x g+b*y g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,hx,hy]
  simp

private theorem zeroCentered : centerWeight (G:=G) (fun _ => 0) = 0 := by
  ext g
  change 0 - (∑ _ : G,(0:ℝ)) / (Fintype.card G : ℝ) = 0
  simp

theorem exact_two_orthogonal_block_mixed_energies
    (U : I → Submodule ℝ (PhysicalWeights G)) {i j : I} (Hij : i ≠ j)
    (x y : PhysicalWeights G) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (cx : ∑ g, x g = 0) (cy : ∑ g, y g = 0)
    (xi : x ∈ U i) (yj : y ∈ U j)
    (xperp : ∀ k, k ≠ i → x ∈ (U k)ᗮ) (yperp : ∀ k, k ≠ j → y ∈ (U k)ᗮ)
    (a b : ℝ) :
    let w := rawMix a b x y
    totalEnergy w (fun _ => 0) (fun _ => 0) = a^2+b^2 ∧
      ∀ k, blockEnergy (U k) w (fun _ => 0) (fun _ => 0) =
        (if k=i then a^2 else 0) + (if k=j then b^2 else 0) := by
  intro w
  have cm : centerWeight w = a • x + b • y := center_rawMix a b x y cx cy
  have inn : ⟪a • x,b • y⟫ = 0 := by
    simp [inner_smul_left,inner_smul_right,Submodule.inner_right_of_mem_orthogonal xi (yperp i Hij)]
  have ax : ‖a • x‖^2 = a^2 := by rw [norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs]
  have bx : ‖b • y‖^2 = b^2 := by rw [norm_smul,hy,mul_one,Real.norm_eq_abs,sq_abs]
  constructor
  · unfold totalEnergy
    rw [Fin.sum_univ_three]
    have H : ‖a • x + b • y‖^2 = ‖a • x‖^2 + ‖b • y‖^2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real inn
    simp [centeredTriple,zeroCentered,cm,H,ax,bx]
  · intro k
    unfold blockEnergy
    rw [Fin.sum_univ_three]
    simp [centeredTriple,zeroCentered,cm,map_add,map_smul]
    by_cases hi : k=i
    · subst k
      rw [Submodule.starProjection_eq_self_iff.mpr xi, (Submodule.starProjection_apply_eq_zero_iff (U i)).mpr (yperp i Hij)]
      simp [ax,Hij]
    by_cases hj : k=j
    · subst k
      rw [(Submodule.starProjection_apply_eq_zero_iff (U j)).mpr (xperp j (Ne.symm Hij)),
        Submodule.starProjection_eq_self_iff.mpr yj]
      simp [bx,Ne.symm Hij]
    · rw [(Submodule.starProjection_apply_eq_zero_iff (U k)).mpr (xperp k hi),
        (Submodule.starProjection_apply_eq_zero_iff (U k)).mpr (yperp k hj)]
      simp [hi,hj]

theorem strict_mixed_witness_for_every_block
    (U : I → Submodule ℝ (PhysicalWeights G)) {i j : I} (Hij : i ≠ j)
    (x y : PhysicalWeights G) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (cx : ∑ g, x g = 0) (cy : ∑ g, y g = 0)
    (xi : x ∈ U i) (yj : y ∈ U j)
    (xperp : ∀ k, k ≠ i → x ∈ (U k)ᗮ) (yperp : ∀ k, k ≠ j → y ∈ (U k)ᗮ)
    (δ : ℝ) (hδ : δ < 1/2) :
    ∃ w : G → ℝ, 0 < totalEnergy w (fun _ => 0) (fun _ => 0) ∧
      ∀ k, blockEnergy (U k) w (fun _ => 0) (fun _ => 0) <
        (1-δ)*totalEnergy w (fun _ => 0) (fun _ => 0) := by
  let w := rawMix 1 1 x y
  have H := exact_two_orthogonal_block_mixed_energies U Hij x y hx hy cx cy xi yj xperp yperp 1 1
  change totalEnergy w (fun _ => 0) (fun _ => 0) = (1:ℝ)^2+1^2 ∧ _ at H
  refine ⟨w,by rw [H.1]; norm_num,fun k => ?_⟩
  rw [H.1,H.2 k]
  by_cases hi : k=i
  · subst k; simp [Hij]; linarith
  by_cases hj : k=j
  · subst k; simp [Ne.symm Hij]; linarith
  · simp [hi,hj]; linarith

theorem strict_purity_band_witness
    (U : I → Submodule ℝ (PhysicalWeights G)) {i j : I} (Hij : i ≠ j)
    (x y : PhysicalWeights G) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (cx : ∑ g, x g = 0) (cy : ∑ g, y g = 0)
    (xi : x ∈ U i) (yj : y ∈ U j)
    (xperp : ∀ k, k ≠ i → x ∈ (U k)ᗮ) (yperp : ∀ k, k ≠ j → y ∈ (U k)ᗮ)
    (δ₁ δ₂ : ℝ) (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ w : G → ℝ, totalEnergy w (fun _ => 0) (fun _ => 0) = 1 ∧
      (1-δ₂) < blockEnergy (U i) w (fun _ => 0) (fun _ => 0) ∧
      blockEnergy (U i) w (fun _ => 0) (fun _ => 0) < (1-δ₁) := by
  let θ := 1-(δ₁+δ₂)/2
  have pl : 0 ≤ θ := by dsimp [θ]; linarith
  have pu : 0 ≤ 1-θ := by dsimp [θ]; linarith
  let w := rawMix (Real.sqrt θ) (Real.sqrt (1-θ)) x y
  have H := exact_two_orthogonal_block_mixed_energies U Hij x y hx hy cx cy xi yj xperp yperp
    (Real.sqrt θ) (Real.sqrt (1-θ))
  change totalEnergy w (fun _ => 0) (fun _ => 0) = Real.sqrt θ ^ 2+Real.sqrt (1-θ)^2 ∧ _ at H
  refine ⟨w,?_,?_,?_⟩
  · rw [H.1,Real.sq_sqrt pl,Real.sq_sqrt pu]; ring
  · rw [H.2 i]; simp [Hij,Real.sq_sqrt pl,θ]; linarith
  · rw [H.2 i]; simp [Hij,Real.sq_sqrt pl,θ]; linarith

#print axioms strict_mixed_witness_for_every_block
#print axioms strict_purity_band_witness
#print axioms exact_two_orthogonal_block_mixed_energies
end
end MAIS.O53
