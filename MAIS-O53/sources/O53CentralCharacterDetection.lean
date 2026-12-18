import O53CentralRegularAction
import Mathlib.LinearAlgebra.Trace

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]

def RegularStable (U : Submodule ℝ (G → ℝ)) : Prop :=
  ∀ g : G, ∀ v ∈ U, regularLeft g v ∈ U

def RegularIrreducible (U : Submodule ℝ (G → ℝ)) : Prop :=
  U ≠ ⊥ ∧ RegularStable U ∧
    ∀ V : Submodule ℝ (G → ℝ), V ≤ U → V ≠ ⊥ → RegularStable V → V = U

theorem exists_regular_irreducible_inside {W : Submodule ℝ (G → ℝ)}
    (hn : W ≠ ⊥) (hw : RegularStable W) :
    ∃ U : Submodule ℝ (G → ℝ), U ≤ W ∧ RegularIrreducible U := by
  classical
  let P := fun n : ℕ => ∃ U : Submodule ℝ (G → ℝ),
    U ≤ W ∧ U ≠ ⊥ ∧ RegularStable U ∧ Module.finrank ℝ U = n
  have hex : ∃ n, P n := ⟨Module.finrank ℝ W,W,le_rfl,hn,hw,rfl⟩
  obtain ⟨U,hUW,hu,huS,hd⟩ := Nat.find_spec hex
  refine ⟨U,hUW,hu,huS,fun V hVU hv hvS => ?_⟩
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVU hne)
  have hmin := Nat.find_min' hex (show P (Module.finrank ℝ V) from
    ⟨V,hVU.trans hUW,hv,hvS,rfl⟩)
  omega

def regularRestricted (U : Submodule ℝ (G → ℝ)) (stable : RegularStable U) (g : G) :
    U →ₗ[ℝ] U :=
  ((regularLeft g).comp U.subtype).codRestrict U (fun v => stable g v v.property)

noncomputable def regularCharacter (U : Submodule ℝ (G → ℝ)) (stable : RegularStable U) (g : G) : ℝ :=
  LinearMap.trace ℝ U (regularRestricted U stable g)

theorem eigen_trace_identity (f : G → ℝ) (U : Submodule ℝ (G → ℝ)) (hU : RegularStable U)
    (μ : ℝ) (eigen : ∀ v ∈ U, centralLinear f v = μ • v) :
    (∑ g : G, f g * regularCharacter U hU g) = μ * (Module.finrank ℝ U : ℝ) := by
  have hsum : (∑ g : G, f g • regularRestricted U hU g) =
      μ • (LinearMap.id : U →ₗ[ℝ] U) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (((∑ g : G, f g • regularRestricted U hU g) v : U) : (G → ℝ)) = μ • (v : G → ℝ)
    have he := eigen (v : G → ℝ) v.property
    rw [centralLinear_is_regular_sum] at he
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul] at he ⊢
    exact he
  have ht := congrArg (LinearMap.trace ℝ U) hsum
  simpa only [regularCharacter, map_sum, map_smul, smul_eq_mul, LinearMap.trace_id] using ht

/-- A nonzero real symmetric class function is detected by the ordinary
character of an actual irreducible subspace of the real regular action. -/
theorem nonzero_symmetric_class_detected_by_irreducible_real_character
    {f : G → ℝ} (hs : SymmetricClassFunction f) (hf : f ≠ 0) :
    ∃ (U : Submodule ℝ (G → ℝ)) (hU : RegularIrreducible U),
      (∑ g : G, f g * regularCharacter U hU.2.1 g) ≠ 0 := by
  obtain ⟨μ,hμ,W,hW,hWS,hE⟩ := nonzero_central_eigenspace_regular_invariant hs hf
  obtain ⟨U,hUW,hU⟩ := exists_regular_irreducible_inside hW hWS
  refine ⟨U,hU,?_⟩
  rw [eigen_trace_identity f U hU.2.1 μ (fun v hv => hE v (hUW hv))]
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU.1
  have hpos : 0 < Module.finrank ℝ U := Module.finrank_pos
  exact mul_ne_zero hμ (by exact_mod_cast (Nat.ne_of_gt hpos))

#print axioms nonzero_symmetric_class_detected_by_irreducible_real_character
end O53
