import O53CentralKernel
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace O53
open scoped BigOperators RealInnerProductSpace
variable {G : Type*} [Group G] [Fintype G]

def centralLinear (f : G → ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := centralAction f
  map_add' u v := by
    funext x
    simp [centralAction, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp [centralAction, mul_left_comm, Finset.mul_sum]

noncomputable def centralEuclidean (f : G → ℝ) :
    EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G :=
  (EuclideanSpace.equiv G ℝ).symm.toLinearEquiv.toLinearMap.comp
    ((centralLinear f).comp (EuclideanSpace.equiv G ℝ).toLinearEquiv.toLinearMap)

theorem centralEuclidean_symmetric (f : G → ℝ) (hf : SymmetricClassFunction f) :
    (centralEuclidean f).IsSymmetric := by
  intro u v
  have h := centralAction_selfAdjoint f hf ((EuclideanSpace.equiv G ℝ) v) ((EuclideanSpace.equiv G ℝ) u)
  simpa [centralEuclidean, PiLp.inner_apply, centralLinear, mul_comm] using h

theorem centralEuclidean_ne_zero {f : G → ℝ} (hf : f ≠ 0) :
    centralEuclidean f ≠ 0 := by
  intro h
  apply hf (centralAction_faithful f ?_)
  intro u
  have h₁ := congrFun (congrArg DFunLike.coe h) ((EuclideanSpace.equiv G ℝ).symm u)
  have h₂ := congrArg ((EuclideanSpace.equiv G ℝ) : EuclideanSpace ℝ G → (G → ℝ)) h₁
  change centralAction f u = 0 at h₂
  exact h₂

/-- A nonzero symmetric real class function has a nonzero-eigenvalue
witness for its actual regular convolution, without trace conventions. -/
theorem centralAction_has_nonzero_eigenvalue {f : G → ℝ}
    (hs : SymmetricClassFunction f) (hf : f ≠ 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∃ v : G → ℝ, v ≠ 0 ∧ centralAction f v = μ • v := by
  let T := centralEuclidean f
  have hT := centralEuclidean_symmetric f hs
  let n := Module.finrank ℝ (EuclideanSpace ℝ G)
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (EuclideanSpace ℝ G) = n)
  have hex : ∃ i : Fin n, hT.eigenvalues rfl i ≠ 0 := by
    by_contra! hzero
    apply centralEuclidean_ne_zero hf
    apply b.toBasis.ext
    intro i
    change T (b i) = 0
    show centralEuclidean f (hT.eigenvectorBasis rfl i) = 0
    rw [hT.apply_eigenvectorBasis, hzero i]
    simp
  obtain ⟨i,hi⟩ := hex
  refine ⟨hT.eigenvalues rfl i,hi,(EuclideanSpace.equiv G ℝ) (b i),?_,?_⟩
  · intro h
    exact b.toBasis.ne_zero i ((EuclideanSpace.equiv G ℝ).injective (by simpa using h))
  · have he := congrArg ((EuclideanSpace.equiv G ℝ) : EuclideanSpace ℝ G → (G → ℝ))
      (hT.apply_eigenvectorBasis (rfl : Module.finrank ℝ (EuclideanSpace ℝ G) = n) i)
    rw [map_smul] at he
    exact he

#print axioms centralAction_has_nonzero_eigenvalue
end O53
