import O53RealOrbitCoefficients
open scoped BigOperators
namespace MAIS.O53
open Matrix
variable {G : Type*} [Group G] {d k : ℕ}

theorem original_real_coefficient_explicit_orbit_split
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0)
    (σ : Representation ℂ G (Fin k → ℂ)) (e : W ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g (v : W), e ⟨originalComplexMatrixRep ρ g v,hs g v v.property⟩ = σ g (e v))
    (i j : Fin d) :
    ∃ a u w : Fin k → ℂ, ∀ g,
      (ρ g i j : ℂ) =
        (∑ r, a r * (σ g u) r) + star (∑ r, a r * (σ g w) r) := by
  classical
  obtain ⟨u,hu,w,hw,h⟩ := original_orbit_split_coefficient ρ W hs x hx hn i j
  let L : (Fin k → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (W.subtype.comp e.symm.toLinearMap)
  have hL (v : W) (g : G) : L (σ g (e v)) = (originalComplexMatrixRep ρ g v) i := by
    rw [← he]
    change ((e.symm (e _)) : W).val i = _
    rw [e.symm_apply_apply]
  have hsum (z : Fin k → ℂ) : L z = ∑ r, L (Pi.single r 1) * z r := by
    have hz : (∑ r : Fin k, z r • Pi.single r (1 : ℂ)) = z := by
      ext s
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun r => L (Pi.single r 1), e ⟨u, hu⟩, e ⟨w, hw⟩, fun g => ?_⟩
  rw [← hsum, ← hsum, hL, hL]
  exact h g

theorem orbit_coefficient_sum_basis
    (σ : Representation ℂ G (Fin k → ℂ)) (a u : Fin k → ℂ) (g : G) :
    (∑ r, a r * (σ g u) r) =
      ∑ r, ∑ s, (a r * u s) * repCoeff σ r s g := by
  classical
  have hu : (∑ s : Fin k, u s • Pi.single s (1 : ℂ)) = u := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs => rw [← hu]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc, repCoeff]

theorem original_real_coefficient_two_matrix_sums
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0)
    (σ : Representation ℂ G (Fin k → ℂ)) (e : W ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g (v : W), e ⟨originalComplexMatrixRep ρ g v,hs g v v.property⟩ = σ g (e v))
    (i j : Fin d) :
    ∃ a u w : Fin k → ℂ, ∀ g, (ρ g i j : ℂ) =
       (∑ r, ∑ s, (a r * u s) * repCoeff σ r s g) +
         star (∑ r, ∑ s, (a r * w s) * repCoeff σ r s g) := by
  obtain ⟨a,u,w,h⟩ := original_real_coefficient_explicit_orbit_split ρ W hs x hx hn σ e he i j
  refine ⟨a,u,w,fun g => ?_⟩
  simpa only [orbit_coefficient_sum_basis] using h g

#print axioms original_real_coefficient_two_matrix_sums
#print axioms original_real_coefficient_explicit_orbit_split
end MAIS.O53
