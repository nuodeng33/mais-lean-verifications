import O53MatrixBlockProjectionBridge
import O53NontrivialOrbitEndpoint

namespace O53
variable {G : Type*} [Group G] [Fintype G] {U : Submodule ℝ (G → ℝ)} {d : ℕ}
open Matrix

theorem regularMatrix_intertwines_coordinates (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) (g : G) (v : U) :
    b.equivFun (regularRestricted U hs g v) =
      MAIS.O53.originalRealMatrixRep (regularMatrixRepresentation hs b) g (b.equivFun v) := by
  rw [MAIS.O53.original_real_matrix_action]
  change (fun i => b.repr (regularRestricted U hs g v) i) =
    LinearMap.toMatrix b b (regularRestricted U hs g) *ᵥ (fun i => b.repr v i)
  exact (LinearMap.toMatrix_mulVec_repr b b (regularRestricted U hs g) v).symm

theorem regularMatrix_nontrivial (h : RegularIrreducible U)
    (b : Module.Basis (Fin d) ℝ U) (hn : ∃ g, regularRestricted U h.2.1 g ≠ 1) :
    ∃ g, regularMatrixRepresentation h.2.1 b g ≠ regularMatrixRepresentation h.2.1 b 1 := by
  obtain ⟨g,hg⟩ := hn
  refine ⟨g,fun eq => hg ?_⟩
  rw [← regularRestricted_one U h.2.1]
  apply LinearMap.ext
  intro v
  apply b.equivFun.injective
  rw [regularMatrix_intertwines_coordinates,regularMatrix_intertwines_coordinates]
  simp only [MAIS.O53.original_real_matrix_action,eq]

theorem regularMatrix_isIrreducible (h : RegularIrreducible U)
    (b : Module.Basis (Fin d) ℝ U) :
    Representation.IsIrreducible (MAIS.O53.originalRealMatrixRep
      (regularMatrixRepresentation h.2.1 b)) := by
  let σ := MAIS.O53.originalRealMatrixRep (regularMatrixRepresentation h.2.1 b)
  let push : Subrepresentation σ → Submodule ℝ (G → ℝ) :=
    fun W => W.toSubmodule.map (U.subtype.comp b.equivFun.symm.toLinearMap)
  have stable (W : Subrepresentation σ) : RegularStable (push W) := by
    intro g v hv
    obtain ⟨q,hq,rfl⟩ := hv
    refine ⟨σ g q,W.apply_mem_toSubmodule g hq,?_⟩
    change ((b.equivFun.symm (σ g q) : U) : G → ℝ) =
      (regularLeft g) ((b.equivFun.symm q : U) : G → ℝ)
    change ((b.equivFun.symm (σ g q) : U) : G → ℝ) = ((regularRestricted U h.2.1 g (b.equivFun.symm q) : U) : G → ℝ)
    apply congrArg Subtype.val
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply, regularMatrix_intertwines_coordinates, b.equivFun.apply_symm_apply]
  have leU (W : Subrepresentation σ) : push W ≤ U := by
    rintro _ ⟨q,_,rfl⟩
    exact (b.equivFun.symm q).property
  have mapInj : Function.Injective (U.subtype.comp b.equivFun.symm.toLinearMap) :=
    Subtype.val_injective.comp b.equivFun.symm.injective
  have pushBot : push (⊥ : Subrepresentation σ) = ⊥ := by
    change (⊥ : Submodule ℝ (Fin d → ℝ)).map _ = ⊥
    exact Submodule.map_bot _
  have pushTop : push (⊤ : Subrepresentation σ) = U := by
    apply le_antisymm (leU _) ?_
    intro v hv
    refine ⟨b.equivFun ⟨v,hv⟩,show _ ∈ (⊤ : Submodule ℝ (Fin d → ℝ)) from Submodule.mem_top,?_⟩
    change ((b.equivFun.symm (b.equivFun (⟨v,hv⟩ : U)) : U) : G → ℝ) = v
    simp
  have pushInjective : Function.Injective push := by
    intro W V he
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.map_injective_of_injective mapInj he
  let : Nontrivial (Subrepresentation σ) :=
    ⟨⟨⊤,⊥,fun eq => h.1 (pushTop.symm.trans ((congrArg push eq).trans pushBot))⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hb : push W = ⊥
  · exact Or.inl (pushInjective (hb.trans pushBot.symm))
  · exact Or.inr (pushInjective ((h.2.2 _ (leU W) hb (stable W)).trans pushTop.symm))

#print axioms regularMatrix_isIrreducible
end O53
