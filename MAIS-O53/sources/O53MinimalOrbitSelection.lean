import O53RealOrbitCoefficients
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Recovery draft only; this file has not replayed in the authoritative 4.37 job.
Uses the exact original matrix representations through the narrow shim.
No replacement of the original realCoefficientBlock is made.
-/


namespace MAIS.O53
noncomputable section
open Matrix

/-- A minimum-dimensional nonzero invariant subspace can be selected inside
the actual complexification. No complete reducibility/algebraic closure is assumed. -/
theorem select_minimal_nonzero_subrepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧
      ∀ U : Subrepresentation ρ, U ≤ W → U ≠ ⊥ → U = W := by
  classical
  have htop : (⊤ : Subrepresentation ρ) ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    intro h
    have hxTop : x ∈ (⊤ : Subrepresentation ρ) := (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    rw [h] at hxTop
    exact hx ((Submodule.mem_bot ℂ).mp hxTop)
  let P (n : ℕ) := ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ Module.finrank ℂ W.toSubmodule = n
  have hP : ∃ n, P n := ⟨Module.finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule, ⊤, htop, rfl⟩
  obtain ⟨W, hW, he⟩ : P (Nat.find hP) := Nat.find_spec hP
  refine ⟨W, hW, fun U hU hn => ?_⟩
  have hr : Nat.find hP ≤ Module.finrank ℂ U.toSubmodule :=
    Nat.find_min' hP ⟨U, hn, rfl⟩
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_of_le_of_finrank_le (show U.toSubmodule ≤ W.toSubmodule from hU)
  rw [he]
  exact hr

/-- Put the actual restricted action on actual finite coordinates. This is a
basis transport, not a replacement representation or a coefficient-space axiom. -/
def restrictedOrbitCoordinates {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (W : Subrepresentation (originalComplexMatrixRep ρ)) :
    W.toSubmodule ≃ₗ[ℂ] (Fin (Module.finrank ℂ W.toSubmodule) → ℂ) :=
  (Module.finBasis ℂ W.toSubmodule).equivFun

def restrictedOrbitAction {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (W : Subrepresentation (originalComplexMatrixRep ρ)) :
    Representation ℂ G (Fin (Module.finrank ℂ W.toSubmodule) → ℂ) :=
  (restrictedOrbitCoordinates ρ W).conjRingEquiv.toMonoidHom.comp W.toRepresentation

theorem restrictedOrbitAction_intertwines {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (W : Subrepresentation (originalComplexMatrixRep ρ)) (g : G) (v : W.toSubmodule) :
    restrictedOrbitAction ρ W g (restrictedOrbitCoordinates ρ W v) =
      restrictedOrbitCoordinates ρ W
        ⟨originalComplexMatrixRep ρ g v, W.apply_mem_toSubmodule g v.property⟩ := by
  simp [restrictedOrbitAction, LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv,
    Subrepresentation.toRepresentation] <;> apply Subtype.ext <;> rfl

end
end MAIS.O53

#print axioms MAIS.O53.select_minimal_nonzero_subrepresentation
#print axioms MAIS.O53.restrictedOrbitAction_intertwines
