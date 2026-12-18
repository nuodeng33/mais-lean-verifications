import O53RealOrbitSum
namespace MAIS.O53
open Matrix
variable {G : Type*} [Group G] {d : ℕ}

/-- Every actual complexified matrix coefficient is the sum of a restricted
coefficient on W and the conjugate of a restricted coefficient on W. -/
theorem original_orbit_split_coefficient
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0) (i j : Fin d) :
    ∃ u ∈ W, ∃ w ∈ W, ∀ g,
      (ρ g i j : ℂ) =
        (originalComplexMatrixRep ρ g u) i +
          star ((originalComplexMatrixRep ρ g w) i) := by
  have ht := original_orbit_sum_top ρ W hs x hx hn
  have he : Pi.single j (1 : ℂ) ∈ W ⊔ orbitConjSubmodule W := by rw [ht]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp he
  refine ⟨u, hu, orbitConj v, hv, ?_⟩
  intro g
  have hcomm (z : Fin d → ℂ) :
      orbitConj (originalComplexMatrixRep ρ g z) =
        originalComplexMatrixRep ρ g (orbitConj z) := by
    change orbitConj (((RingHom.mapMatrix Complex.ofRealHom) (ρ g)).toLinAlgEquiv' z) = _
    simp only [Matrix.toLinAlgEquiv'_apply]
    ext k
    simp [orbitConj, originalComplexMatrixRep, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec,
      dotProduct, RingHom.mapMatrix_apply, mul_comm]
  rw [← original_complex_matrix_rep_coeff ρ, repCoeff, ← huv, map_add]
  have hr := congrFun (hcomm v) i
  change star ((originalComplexMatrixRep ρ g v) i) =
    (originalComplexMatrixRep ρ g (orbitConj v)) i at hr
  rw [← hr, star_star]
  rfl
#print axioms original_orbit_split_coefficient
end MAIS.O53
