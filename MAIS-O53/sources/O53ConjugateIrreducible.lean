import O53ActualHermitianSchur

namespace MAIS.O53
open Matrix
variable {G : Type*} [Group G] {d : ℕ}

def coordStar (v : Fin d → ℂ) : Fin d → ℂ := fun i => star (v i)

@[simp] theorem coordStar_twice (v : Fin d → ℂ) : coordStar (coordStar v) = v := by
  funext i
  simp [coordStar]

@[simp] theorem coordStar_zero : coordStar (0 : Fin d → ℂ) = 0 := by
  funext i
  simp [coordStar]

theorem coordStar_intertwines (σ : Representation ℂ G (Fin d → ℂ)) (g : G) (v : Fin d → ℂ) :
    coordStar (σ g v) = conjugateCoefficientAction σ g (coordStar v) := by
  let M := coefficientMatrix σ g
  have a : σ g = Matrix.toLinAlgEquiv' M :=
    (Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _).symm
  conv_lhs => rw [a]
  funext i
  change star ((Matrix.toLinAlgEquiv' M v) i) =
    Matrix.toLinAlgEquiv' ((RingHom.mapMatrix (starRingEnd ℂ)) M) (coordStar v) i
  simp [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec, dotProduct, coordStar, star_mul']

def pullbackConjugateSubrepresentation (σ : Representation ℂ G (Fin d → ℂ))
    (W : Subrepresentation (conjugateCoefficientAction σ)) : Subrepresentation σ where
  toSubmodule :=
    { carrier := {v | coordStar v ∈ W.toSubmodule}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        have eq : coordStar (v+w) = coordStar v + coordStar w := by
          funext i
          simp [coordStar]
        change coordStar (v+w) ∈ W.toSubmodule
        rw [eq]
        exact W.toSubmodule.add_mem hv hw
      smul_mem' := by
        intro c v hv
        have eq : coordStar (c • v) = star c • coordStar v := by
          funext i
          simp [coordStar,star_mul']
        change coordStar (c • v) ∈ W.toSubmodule
        rw [eq]
        exact W.toSubmodule.smul_mem _ hv }
  apply_mem_toSubmodule g := by
    intro v hv
    change coordStar (σ g v) ∈ W.toSubmodule
    rw [coordStar_intertwines]
    exact W.apply_mem_toSubmodule g hv

@[simp] theorem pullback_conjugate_bot (σ : Representation ℂ G (Fin d → ℂ)) :
    pullbackConjugateSubrepresentation σ ⊥ = ⊥ := by
  apply SetLike.ext
  intro v
  change coordStar v ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) ↔ v ∈ (⊥ : Submodule ℂ (Fin d → ℂ))
  simp only [Submodule.mem_bot]
  constructor
  · intro a
    simpa using congrArg coordStar a
  · rintro rfl; simp

@[simp] theorem pullback_conjugate_top (σ : Representation ℂ G (Fin d → ℂ)) :
    pullbackConjugateSubrepresentation σ ⊤ = ⊤ := by
  apply SetLike.ext
  intro v
  change coordStar v ∈ (⊤ : Submodule ℂ (Fin d → ℂ)) ↔ v ∈ (⊤ : Submodule ℂ (Fin d → ℂ))
  simp

theorem pullback_conjugate_injective (σ : Representation ℂ G (Fin d → ℂ)) :
    Function.Injective (pullbackConjugateSubrepresentation σ) := by
  intro U V e
  apply SetLike.ext
  intro v
  have ev : coordStar v ∈ pullbackConjugateSubrepresentation σ U ↔
      coordStar v ∈ pullbackConjugateSubrepresentation σ V := by rw [e]
  change coordStar (coordStar v) ∈ U.toSubmodule ↔ coordStar (coordStar v) ∈ V.toSubmodule at ev
  change v ∈ U.toSubmodule ↔ v ∈ V.toSubmodule
  simpa only [coordStar_twice] using ev

theorem conjugate_action_irreducible (σ : Representation ℂ G (Fin d → ℂ))
    [Representation.IsIrreducible σ] :
    Representation.IsIrreducible (conjugateCoefficientAction σ) := by
  have hne : (⊥ : Subrepresentation (conjugateCoefficientAction σ)) ≠ ⊤ := by
    intro e
    have h := congrArg (pullbackConjugateSubrepresentation σ) e
    exact bot_ne_top (by simpa only [pullback_conjugate_bot,pullback_conjugate_top] using h)
  letI : Nontrivial (Subrepresentation (conjugateCoefficientAction σ)) := ⟨⟨⊥,⊤,hne⟩⟩
  refine ⟨fun U => ?_⟩
  rcases eq_bot_or_eq_top (pullbackConjugateSubrepresentation σ U) with a|a
  · exact Or.inl (pullback_conjugate_injective σ (a.trans (pullback_conjugate_bot σ).symm))
  · exact Or.inr (pullback_conjugate_injective σ (a.trans (pullback_conjugate_top σ).symm))

#print axioms conjugate_action_irreducible
end MAIS.O53

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

/-- Any two distinct conjugacy orbits of irreducible representations
give counting-orthogonal real coefficient spaces. -/
theorem distinct_conjugacy_orbit_real_spaces_orthogonal
    (σ : Representation ℂ G (Fin d → ℂ)) (τ : Representation ℂ G (Fin k → ℂ))
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    (different : IsEmpty (Representation.Equiv σ τ))
    (conjDifferent : IsEmpty (Representation.Equiv (conjugateCoefficientAction σ) τ))
    {v w : G → ℝ} (hv : v ∈ orbitRealCoeffSpan σ) (hw : w ∈ orbitRealCoeffSpan τ) :
    ∑ g : G, v g * w g = 0 := by
  letI := conjugate_action_irreducible σ
  exact actual_real_coeff_spaces_orthogonal σ τ different conjDifferent hv hw

#print axioms distinct_conjugacy_orbit_real_spaces_orthogonal
end MAIS.O53
