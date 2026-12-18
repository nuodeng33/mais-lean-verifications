import O53IndexedOrbitWitnesses
import O53MixedBandNeighborhood

namespace MAIS.O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {d : ℕ}

def fixedSubrepresentation (σ : Representation ℂ G (Fin d → ℂ)) : Subrepresentation σ where
  toSubmodule :=
    { carrier := {v | ∀ g, σ g v = v}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw g
        change σ g (v+w) = v+w
        rw [map_add, hv g, hw g]
      smul_mem' := by
        intro c v hv g
        change σ g (c • v) = c • v
        rw [map_smul, hv g] }
  apply_mem_toSubmodule g := by
    intro v hv
    change ∀ k, σ k (σ g v) = σ g v
    rw [show σ g v = v from hv g]
    exact hv

theorem fixed_subrepresentation_bot_of_nontrivial
    (σ : Representation ℂ G (Fin d → ℂ)) [Representation.IsIrreducible σ]
    (different : ∃ g, σ g ≠ σ 1) : fixedSubrepresentation σ = ⊥ := by
  rcases eq_bot_or_eq_top (fixedSubrepresentation σ) with bot|top
  · exact bot
  · obtain ⟨g,hg⟩ := different
    exfalso
    apply hg
    apply LinearMap.ext
    intro v
    have hv : v ∈ fixedSubrepresentation σ := by
      rw [top]
      exact Submodule.mem_top
    change ∀ g, σ g v = v at hv
    simp [hv g]

theorem complex_coeff_sum_zero (σ : Representation ℂ G (Fin d → ℂ))
    [Representation.IsIrreducible σ] (different : ∃ g, σ g ≠ σ 1) (i j : Fin d) :
    ∑ g : G, repCoeff σ i j g = 0 := by
  classical
  let v : Fin d → ℂ := Pi.single j 1
  let u : Fin d → ℂ := ∑ g : G, σ g v
  have fixed : u ∈ fixedSubrepresentation σ := by
    change ∀ k, σ k u = u
    intro k
    simp only [u,map_sum]
    simp_rw [← mul_apply_eq_comp, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => σ g v)
  rw [fixed_subrepresentation_bot_of_nontrivial σ different] at fixed
  change u ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) at fixed
  have h := congrArg (fun z : Fin d → ℂ => z i)
    (show u = 0 from (Submodule.mem_bot ℂ).mp fixed)
  simpa only [u,v,Finset.sum_apply,Pi.zero_apply,repCoeff] using h

theorem all_actual_nontrivial_orbit_coefficients_centered
    (σ : Representation ℂ G (Fin d → ℂ))
    [Representation.IsIrreducible σ] (different : ∃ g, σ g ≠ σ 1)
    {f : G → ℝ} (hf : f ∈ orbitRealCoeffSpan σ) : ∑ x, f x = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i,j,b⟩,rfl⟩
    let A : ℂ →+ ℝ := if b then Complex.imAddGroupHom else Complex.reAddGroupHom
    have H := congrArg A (complex_coeff_sum_zero σ different i j)
    simp only [map_sum,map_zero] at H
    cases b <;> exact H
  | zero => simp
  | add f k _ _ F K => simp [Pi.add_apply,Finset.sum_add_distrib,F,K]
  | smul c f _ F => simpa [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,F]

theorem actual_irreducible_has_positive_identity_coeff
    (σ : Representation ℂ G (Fin d → ℂ)) [Representation.IsIrreducible σ] :
    ∃ f ∈ orbitRealCoeffSpan σ, f 1 > 0 := by
  classical
  have h : 0 < d := by
    by_contra! n
    have e : d=0 := by omega
    subst d
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    apply SetLike.ext
    intro f
    have q : f=(0 : Fin 0 → ℂ) := Subsingleton.elim _ _
    rw [q]
    constructor <;> intro _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  let i : Fin d := ⟨0,h⟩
  refine ⟨fun g => (repCoeff σ i i g).re, Submodule.subset_span ⟨(i,i,false),rfl⟩,?_⟩
  simp [repCoeff]

#print axioms all_actual_nontrivial_orbit_coefficients_centered
#print axioms actual_irreducible_has_positive_identity_coeff
end MAIS.O53

namespace MAIS.O53
variable {G : Type*} [Group G] [Fintype G] {I : Type*} [Finite I]

/-- In a finite family of actual orbit representatives, every pair of
nontrivial distinct classes supplies a nonempty mixed open set and
a nonempty open band for the first class. -/
theorem actual_nontrivial_orbits_mixed_and_band_open (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) (ni : ∃ g, ρ i g ≠ ρ i 1) (nj : ∃ g, ρ j g ≠ ρ j 1)
    (δ₁ δ₂ : ℝ) (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let U := actualOrbitBlocks dim ρ
    IsOpen (mixedOpen U δ₂) ∧ (mixedOpen U δ₂).Nonempty ∧
      IsOpen (bandOpen (U i) δ₁ δ₂) ∧ (bandOpen (U i) δ₁ δ₂).Nonempty := by
  classical
  letI := simple i
  letI := simple j
  obtain ⟨f,hf,pf⟩ := actual_irreducible_has_positive_identity_coeff (ρ i)
  obtain ⟨g,hg,pg⟩ := actual_irreducible_has_positive_identity_coeff (ρ j)
  have fn : f ≠ 0 := by
    intro z
    simp [z] at pf
  have gn : g ≠ 0 := by
    intro z
    simp [z] at pg
  have fc := all_actual_nontrivial_orbit_coefficients_centered (ρ i) ni hf
  have gc := all_actual_nontrivial_orbit_coefficients_centered (ρ j) nj hg
  obtain ⟨⟨u,hu,hu'⟩,⟨w,hw,hl,hh⟩⟩ :=
    actual_orbit_family_mixed_and_band_witnesses dim ρ simple distinct distinctConj ne
      hf hg fn gn fc gc δ₁ δ₂ h₁ h₁₂ h₂
  refine ⟨actual_mixed_neuron_margin_is_open _ _, ⟨(u,0,0),?_⟩,
    actual_purity_band_margin_is_open _ _ _, ⟨(w,0,0),?_⟩⟩
  · exact ⟨hu,hu'⟩
  · change 0 < totalEnergy w (fun _ => 0) (fun _ => 0) ∧
      (1-δ₂)*totalEnergy w (fun _ => 0) (fun _ => 0) < blockEnergy (actualOrbitBlocks dim ρ i) w (fun _ => 0) (fun _ => 0) ∧
      blockEnergy (actualOrbitBlocks dim ρ i) w (fun _ => 0) (fun _ => 0) < (1-δ₁)*totalEnergy w (fun _ => 0) (fun _ => 0)
    rw [hw,mul_one,mul_one]
    exact ⟨by norm_num,hl,hh⟩

#print axioms actual_nontrivial_orbits_mixed_and_band_open
end MAIS.O53
