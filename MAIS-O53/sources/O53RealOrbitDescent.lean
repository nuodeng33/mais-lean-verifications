import Mathlib.LinearAlgebra.Complex.Module
import O53RealTraceSupport
namespace MAIS.O53
open Matrix
noncomputable section
variable {d : ℕ}

private def emb (x : Fin d → ℝ) : Fin d → ℂ := fun i => x i
private def re (x : Fin d → ℂ) : Fin d → ℝ := fun i => (x i).re
private def im (x : Fin d → ℂ) : Fin d → ℝ := fun i => (x i).im
private def conj (x : Fin d → ℂ) : Fin d → ℂ := fun i => star (x i)

private theorem split_coord (x : Fin d → ℂ) :
    emb (re x) + Complex.I • emb (im x) = x := by
  ext i
  change ((x i).re : ℂ) + Complex.I * ((x i).im : ℂ) = x i
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (x i)

theorem original_conjugation_closed_real_descent
    (S : Submodule ℂ (Fin d → ℂ))
    (hc : ∀ x ∈ S, conj x ∈ S) (x : Fin d → ℂ) (hx : x ∈ S) :
    emb (re x) ∈ S ∧ emb (im x) ∈ S := by
  constructor
  · have he : emb (re x) = (2 : ℂ)⁻¹ • (x + conj x) := by
      ext i
      apply Complex.ext <;>
        simp [emb,re,conj,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im] ; ring
    rw [he]
    exact S.smul_mem _ (S.add_mem hx (hc x hx))
  · have he : emb (im x) = (-(2 : ℂ)⁻¹ * Complex.I) • (x - conj x) := by
      ext i
      apply Complex.ext <;>
        simp [emb,im,conj,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im] ; ring
    rw [he]
    exact S.smul_mem _ (S.sub_mem hx (hc x hx))

theorem original_conjugation_closed_real_descent_nonzero
    (S : Submodule ℂ (Fin d → ℂ)) (hc : ∀ x ∈ S, conj x ∈ S)
    (x : Fin d → ℂ) (hx : x ∈ S) (hn : x ≠ 0) :
    ∃ y : Fin d → ℝ, y ≠ 0 ∧ emb y ∈ S := by
  have h := original_conjugation_closed_real_descent S hc x hx
  by_cases hr : re x = 0
  · refine ⟨im x, ?_, h.2⟩
    intro hi
    apply hn
    rw [← split_coord x, hr, hi]
    have h0 : emb (0 : Fin d → ℝ) = 0 := by ext i; simp [emb]
    simp [h0]
  · exact ⟨re x, hr, h.1⟩
theorem original_real_descent_forces_top
    {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (S : Submodule ℂ (Fin d → ℂ))
    (hc : ∀ x ∈ S, conj x ∈ S)
    (hs : ∀ (g : G) (x : Fin d → ℝ), emb x ∈ S → emb (ρ g *ᵥ x) ∈ S)
    (x : Fin d → ℂ) (hx : x ∈ S) (hn : x ≠ 0) : S = ⊤ := by
  let E : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
    { toFun := emb
      map_add' := by intro v w; ext i; simp [emb]
      map_smul' := by intro a v; ext i; simp [emb, Complex.real_smul] }
  let U : Subrepresentation (originalRealMatrixRep ρ) :=
    ⟨(S.restrictScalars ℝ).comap E, fun g v hv => hs g v hv⟩
  obtain ⟨y, hy, hyS⟩ := original_conjugation_closed_real_descent_nonzero S hc x hx hn
  have hu : y ∈ U := hyS
  rcases eq_bot_or_eq_top U with h | h
  · rw [h] at hu
    exact (hy hu).elim
  · apply top_unique
    intro z _
    have hm (v : Fin d → ℝ) : emb v ∈ S := by
      change v ∈ U
      rw [h]
      trivial
    rw [← split_coord z]
    exact S.add_mem (hm _) (S.smul_mem _ (hm _))

end
end MAIS.O53
#print axioms MAIS.O53.original_conjugation_closed_real_descent
#print axioms MAIS.O53.original_conjugation_closed_real_descent_nonzero
#print axioms MAIS.O53.original_real_descent_forces_top
