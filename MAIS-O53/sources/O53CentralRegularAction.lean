import O53CentralEigenWitness

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]

def regularLeft (g : G) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun v y := v (g⁻¹*y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centralLinear_is_regular_sum (f : G → ℝ) :
    centralLinear f = ∑ g : G, f g • regularLeft g := by
  ext v x
  change centralAction f v x = ((∑ g : G, f g • regularLeft g) v) x
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  unfold centralAction
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight x)
  rw [← Equiv.sum_comp e (fun y => centralKernel f x y * v y)]
  apply Finset.sum_congr rfl
  intro g _
  change f (x * (g⁻¹*x)⁻¹) * v (g⁻¹*x) = f g * v (g⁻¹*x)
  simp

theorem centralEigenSpace_regular_invariant (f : G → ℝ) (hf : SymmetricClassFunction f)
    (μ : ℝ) (g : G) {v : G → ℝ} (hv : v ∈ Module.End.eigenspace (centralLinear f) μ) :
    regularLeft g v ∈ Module.End.eigenspace (centralLinear f) μ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  funext y
  have h := centralAction_equivariant f hf v g (g⁻¹*y)
  simp only [← mul_assoc g g⁻¹ y, mul_inv_cancel, one_mul] at h
  exact h.trans (congrFun hv (g⁻¹*y))

theorem nonzero_central_eigenspace_regular_invariant {f : G → ℝ}
    (hs : SymmetricClassFunction f) (hf : f ≠ 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∃ W : Submodule ℝ (G → ℝ), W ≠ ⊥ ∧
      (∀ g : G, ∀ v ∈ W, regularLeft g v ∈ W) ∧
      ∀ v ∈ W, centralLinear f v = μ • v := by
  obtain ⟨μ,hμ,v,hv,he⟩ := centralAction_has_nonzero_eigenvalue hs hf
  let W := Module.End.eigenspace (centralLinear f) μ
  have hm : v ∈ W := Module.End.mem_eigenspace_iff.mpr he
  refine ⟨μ,hμ,W, ?_, centralEigenSpace_regular_invariant f hs μ,?_⟩
  · intro hbot
    exact hv (by simpa using (hbot ▸ hm : v ∈ (⊥ : Submodule ℝ (G → ℝ))))
  · intro w hw
    exact Module.End.mem_eigenspace_iff.mp hw

#print axioms centralLinear_is_regular_sum
#print axioms nonzero_central_eigenspace_regular_invariant
end O53
