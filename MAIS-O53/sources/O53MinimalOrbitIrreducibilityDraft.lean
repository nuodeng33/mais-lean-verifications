/- Unverified source continuation for original O53 authored conjecture, authoritative Lean 4.37.0-rc1. -/
import O53MinimalOrbitSelection
namespace MAIS.O53
noncomputable section
open Matrix

theorem simple_of_minimal_with_intertwiner {G V X : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G V} (σ : Representation ℂ G X)
    (W : Subrepresentation ρ) (hW : W ≠ ⊥)
    (hmin : ∀ U : Subrepresentation ρ, U ≤ W → U ≠ ⊥ → U = W)
    (T : X →ₗ[ℂ] V) (hinj : Function.Injective T)
    (hT : LinearMap.range T = W.toSubmodule)
    (he : ∀ g x, T (σ g x) = ρ g (T x)) :
    IsSimpleOrder (Subrepresentation σ) := by
  let push (U : Subrepresentation σ) : Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.map T
      apply_mem_toSubmodule := by
        intro g v hv
        obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
        exact Submodule.mem_map.mpr ⟨σ g x,U.apply_mem_toSubmodule g hx,he g x⟩ }
  have hle (U : Subrepresentation σ) : push U ≤ W := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Submodule.mem_map.mp hv
    change T x ∈ W.toSubmodule
    rw [← hT]
    exact LinearMap.mem_range_self T x
  have hbot : push (⊥ : Subrepresentation σ) = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.map_bot _
  have htop : push (⊤ : Subrepresentation σ) = W := by
    apply Subrepresentation.toSubmodule_injective
    change (⊤ : Submodule ℂ X).map T = _
    rw [Submodule.map_top, hT]
  have hnt : (⊤ : Subrepresentation σ) ≠ ⊥ := by
    intro hh
    exact hW (htop.symm.trans ((congrArg push hh).trans hbot))
  letI : Nontrivial (Subrepresentation σ) := ⟨⟨⊤, ⊥, hnt⟩⟩
  refine ⟨fun U => ?_⟩
  by_cases h : push U = ⊥
  · left
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm ?_ bot_le
    intro x hx
    have htx : T x ∈ (push U).toSubmodule := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    rw [h] at htx
    have hz : T x = 0 := (Submodule.mem_bot ℂ).mp htx
    exact (Submodule.mem_bot ℂ).mpr (hinj (hz.trans T.map_zero.symm))
  · right
    have hUW := hmin (push U) (hle U) h
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm le_top ?_
    intro x _
    have htx : T x ∈ W.toSubmodule := by
      rw [← hT]
      exact LinearMap.mem_range_self T x
    rw [← hUW] at htx
    obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp htx
    rwa [hinj heq] at hy

theorem restricted_simple_of_minimal {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (W : Subrepresentation ρ) (hW : W ≠ ⊥)
    (hmin : ∀ U : Subrepresentation ρ, U ≤ W → U ≠ ⊥ → U = W) :
    IsSimpleOrder (Subrepresentation W.toRepresentation) := by
  apply simple_of_minimal_with_intertwiner W.toRepresentation W hW hmin W.toSubmodule.subtype
  · exact Subtype.val_injective
  · exact Submodule.range_subtype _
  · intro g x
    rfl

theorem restrictedOrbitAction_simple_of_minimal {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (W : Subrepresentation (originalComplexMatrixRep ρ)) (hW : W ≠ ⊥)
    (hmin : ∀ U : Subrepresentation (originalComplexMatrixRep ρ), U ≤ W → U ≠ ⊥ → U = W) :
    IsSimpleOrder (Subrepresentation (restrictedOrbitAction ρ W)) := by
  let e := restrictedOrbitCoordinates ρ W
  let T := W.toSubmodule.subtype.comp e.symm.toLinearMap
  apply simple_of_minimal_with_intertwiner (restrictedOrbitAction ρ W) W hW hmin T
  · exact Subtype.val_injective.comp e.symm.injective
  · ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact (e.symm x).property
    · intro hv
      exact ⟨e ⟨v,hv⟩, by simp [T]⟩
  · intro g x
    let y := e.symm x
    have hy : e y = x := e.apply_symm_apply x
    conv_lhs => rw [← hy, restrictedOrbitAction_intertwines ρ W]
    simp [T, e, y]
end
end MAIS.O53
#print axioms MAIS.O53.restricted_simple_of_minimal
#print axioms MAIS.O53.restrictedOrbitAction_simple_of_minimal
