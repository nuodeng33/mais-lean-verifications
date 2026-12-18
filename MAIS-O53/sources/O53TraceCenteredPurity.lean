import O53TracePolarization

namespace MAIS.O53
open Matrix
open scoped BigOperators
noncomputable section
variable {G : Type*} [Group G] [Fintype G] {d : ℕ}

private theorem sum_action_zero_of_nontrivial_irreducible
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (π : Representation ℝ G V) [Representation.IsIrreducible π]
    (hπ : ∃ g, π g ≠ π 1) (x : V) : (∑ g, π g x) = 0 := by
  classical
  let fixed : Submodule ℝ V := {
    carrier := {v | ∀ g : G, π g v = v}
    zero_mem' a := (π a).map_zero
    add_mem' hx hy a := by rw [map_add,hx a,hy a]
    smul_mem' c v hv a := by rw [map_smul,hv a] }
  let I : Subrepresentation π :=
    ⟨fixed, fun g v hv => by
      change ∀ a : G, π a v = v at hv
      rw [hv g]; exact hv⟩
  have bot : I = ⊥ := by
    rcases eq_bot_or_eq_top I with B|T
    · exact B
    · obtain ⟨g,hg⟩ := hπ
      exfalso
      apply hg
      ext z
      have hz : z ∈ I.toSubmodule := by
        rw [T]
        change z ∈ (⊤ : Submodule ℝ V)
        exact Submodule.mem_top
      change ∀ a : G, π a z = z at hz
      rw [hz g]
      simp
  have inI : (∑ g, π g x) ∈ I.toSubmodule := by
    change ∀ a : G, π a (∑ g, π g x) = ∑ g, π g x
    intro a
    rw [map_sum]
    have H (g : G) : π a (π g x) = π (a*g) x :=
      congrArg (fun f : V →ₗ[ℝ] V => f x) (π.map_mul a g).symm
    simp_rw [H]
    exact Function.Bijective.sum_comp (Group.mulLeft_bijective a) (fun g => π g x)
  rw [bot] at inI
  change (∑ g, π g x) ∈ (⊥ : Submodule ℝ V) at inI
  simpa using inI

private def sumFunctional : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ g, f g
  map_add' f w := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

theorem nontrivial_original_coeff_block_has_zero_mean
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) :
    originalRealCoeffSpan ρ ≤ (sumFunctional (G:=G)).ker := by
  have hπ : ∃ g, originalRealMatrixRep ρ g ≠ originalRealMatrixRep ρ 1 := by
    obtain ⟨g,hg⟩ := hρ
    exact ⟨g, fun H => hg (Matrix.toLinAlgEquiv'.injective H)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  change (∑ g, ρ g i j) = 0
  have V := sum_action_zero_of_nontrivial_irreducible (originalRealMatrixRep ρ) hπ (Pi.single j 1)
  have h := congrArg (fun f : Fin d → ℝ => f i) V
  simpa only [Finset.sum_apply,original_real_matrix_action,Matrix.mulVec_single_one,Pi.zero_apply,Matrix.col_apply] using h

theorem center_of_trace_channel_is_same_physical_coefficient
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) (A : ℝ) (e : TraceIndex d) (s : Fin 3) :
    centerWeight (traceChannel ρ A e s) = WithLp.toLp 2 (traceChannel ρ A e s) := by
  have H := nontrivial_original_coeff_block_has_zero_mean ρ hρ (traceChannel_in_original_coefficients ρ A e s)
  rw [LinearMap.mem_ker] at H
  change (∑ g, traceChannel ρ A e s g) = 0 at H
  ext g
  change traceChannel ρ A e s g - (∑ b, traceChannel ρ A e s b) / (Fintype.card G : ℝ) =
    traceChannel ρ A e s g
  simp [H]

theorem trace_centered_block_energy_eq_total
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) (A : ℝ) (e : TraceIndex d) :
    let U := asPhysical (originalRealCoeffSpan ρ)
    let u := traceChannel ρ A e 0
    let v := traceChannel ρ A e 1
    let w := traceChannel ρ A e 2
    blockEnergy U u v w = totalEnergy u v w := by
  intro U u v w
  have memOne (s : Fin 3) : centerWeight (traceChannel ρ A e s) ∈ U := by
    rw [center_of_trace_channel_is_same_physical_coefficient ρ hρ]
    exact Submodule.mem_map.mpr ⟨_,traceChannel_in_original_coefficients ρ A e s,rfl⟩
  have every (s : Fin 3) : centeredTriple u v w s ∈ U := by
    fin_cases s
    · exact memOne 0
    · exact memOne 1
    · exact memOne 2
  unfold blockEnergy totalEnergy
  exact Finset.sum_congr rfl (fun j _ => by rw [Submodule.starProjection_eq_self_iff.mpr (every j)])

theorem nondead_trace_channel_triple_is_original_pure
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) (A : ℝ) (e : TraceIndex d)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let U := asPhysical (originalRealCoeffSpan ρ)
    let u := traceChannel ρ A e 0
    let v := traceChannel ρ A e 1
    let w := traceChannel ρ A e 2
    paperPure U δ u v w ↔ 0 < totalEnergy u v w := by
  intro U u v w
  have H : blockEnergy U u v w = totalEnergy u v w := trace_centered_block_energy_eq_total ρ hρ A e
  constructor
  · exact fun P => P.1
  · intro T
    refine ⟨T,?_⟩
    rw [H,div_self T.ne']
    linarith

#print axioms nontrivial_original_coeff_block_has_zero_mean
#print axioms center_of_trace_channel_is_same_physical_coefficient
#print axioms trace_centered_block_energy_eq_total
#print axioms nondead_trace_channel_triple_is_original_pure
end
end MAIS.O53
