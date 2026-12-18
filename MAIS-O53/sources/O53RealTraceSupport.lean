/- Recovery-only shim for the original declarations needed by
O53RealOrbitDescent. This intentionally does not claim to restore the
original O53RealTraceSupport module's full network API. Uncompiled. -/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

open Matrix
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] {d : ℕ}

def originalRealMatrixRep (ρ : G →* Matrix (Fin d) (Fin d) ℝ) :
    Representation ℝ G (Fin d → ℝ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ

theorem original_real_matrix_action (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (g : G) (x : Fin d → ℝ) :
    originalRealMatrixRep ρ g x = ρ g *ᵥ x :=
  Matrix.toLinAlgEquiv'_apply _ _

def originalComplexMatrixRep (ρ : G →* Matrix (Fin d) (Fin d) ℝ) :
    Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((RingHom.mapMatrix Complex.ofRealHom).toMonoidHom.comp ρ)

noncomputable def repCoeff (ρ : Representation ℂ G (Fin d → ℂ)) (i j : Fin d) : G → ℂ :=
  fun a => ρ a (Pi.single j 1) i

theorem original_complex_matrix_rep_coeff
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (a : G) (i j : Fin d) :
    repCoeff (originalComplexMatrixRep ρ) i j a = (ρ a i j : ℂ) := by
  change Matrix.toLinAlgEquiv' ((RingHom.mapMatrix Complex.ofRealHom) (ρ a)) (Pi.single j 1) i = _
  rw [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single_one]
  rfl

end
end MAIS.O53
