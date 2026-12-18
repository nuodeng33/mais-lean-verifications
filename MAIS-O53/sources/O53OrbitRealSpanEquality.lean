import O53OrbitRealCoefficientSpan
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace MAIS.O53
open scoped BigOperators
open Matrix
variable {G : Type*} [Group G] {d k : ℕ}

noncomputable def originalRealCoeffSpan (ρ : G →* Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (G → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : Fin d × Fin d => fun g => ρ g p.1 p.2))

theorem linear_functional_expand (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (y : Fin d → ℂ) :
    L y = ∑ i, L (Pi.single i 1) * y i := by
  classical
  have hy : (∑ i : Fin d, y i • Pi.single i (1 : ℂ)) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hy]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem restrict_matrixCoeff_expands_in_original
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (σ : Representation ℂ G (Fin k → ℂ)) (e : W ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g (v : W), e ⟨originalComplexMatrixRep ρ g v,hs g v v.property⟩ = σ g (e v))
    (i j : Fin k) :
    ∃ a : Fin d → Fin d → ℂ, ∀ g, repCoeff σ i j g = ∑ r, ∑ s, a r s * (ρ g r s : ℂ) := by
  let f : W →ₗ[ℂ] ℂ := (LinearMap.proj i).comp e.toLinearMap
  obtain ⟨L,hL⟩ := LinearMap.exists_extend f
  let z : W := e.symm (Pi.single j 1)
  let a : Fin d → ℂ := fun r => L (Pi.single r 1)
  refine ⟨fun r s => a r * (z : Fin d → ℂ) s, fun g => ?_⟩
  have hz (v : W) : L (v : Fin d → ℂ) = (e v) i :=
    DFunLike.congr_fun hL v
  have H : L (originalComplexMatrixRep ρ g (z : Fin d → ℂ)) = repCoeff σ i j g := by
    trans e ⟨originalComplexMatrixRep ρ g z, hs g z z.property⟩ i
    · exact hz ⟨originalComplexMatrixRep ρ g z, hs g z z.property⟩
    rw [he]
    simp [z,repCoeff]
  rw [← H, linear_functional_expand, orbit_coefficient_sum_basis]
  simp_rw [original_complex_matrix_rep_coeff, a]

private theorem original_parts_mem
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (a : Fin d → Fin d → ℂ)
    (imag : Bool) :
    (fun g => if imag then (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).im
              else (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).re) ∈ originalRealCoeffSpan ρ := by
  let H : ℂ →+ ℝ := if imag then Complex.imAddGroupHom else Complex.reAddGroupHom
  have bits : (fun g => if imag then (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).im
              else (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).re) =
      (fun g => H (∑ r, ∑ s, a r s * (ρ g r s : ℂ))) := by
    cases imag <;> rfl
  rw [bits]
  let c (r s : Fin d) : G → ℝ := fun g => ρ g r s
  have inc (r s : Fin d) : c r s ∈ originalRealCoeffSpan ρ :=
    Submodule.subset_span ⟨(r,s), rfl⟩
  have hS : (∑ r, ∑ s, (H (a r s)) • c r s) ∈ originalRealCoeffSpan ρ :=
    Submodule.sum_mem _ (fun r _ => Submodule.sum_mem _ (fun s _ =>
      (originalRealCoeffSpan ρ).smul_mem _ (inc r s)))
  have eq : (fun g => H (∑ r, ∑ s, a r s * (ρ g r s : ℂ))) =
      ∑ r, ∑ s, (H (a r s)) • c r s := by
    funext g
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    cases imag <;> simp [H,c,Complex.mul_re,Complex.mul_im]
  rw [eq]
  exact hS

theorem original_real_coeff_space_is_exact_complex_orbit_real_span
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0)
    (σ : Representation ℂ G (Fin k → ℂ)) (e : W ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g (v : W), e ⟨originalComplexMatrixRep ρ g v,hs g v v.property⟩ = σ g (e v)) :
    originalRealCoeffSpan ρ = orbitRealCoeffSpan σ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact original_real_matrix_coeff_mem_exact_orbit_span ρ W hs x hx hn σ e he i j
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j,b⟩,rfl⟩
    obtain ⟨a,ha⟩ := restrict_matrixCoeff_expands_in_original ρ W hs σ e he i j
    have E : (fun g => if b then (repCoeff σ i j g).im else (repCoeff σ i j g).re) =
      (fun g => if b then (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).im
                else (∑ r, ∑ s, a r s * (ρ g r s : ℂ)).re) := by
      funext g
      rw [ha g]
    have K := original_parts_mem ρ a b
    rw [← E] at K
    cases b <;> exact K

#print axioms restrict_matrixCoeff_expands_in_original
#print axioms original_real_coeff_space_is_exact_complex_orbit_real_span
end MAIS.O53
