import O53ConjugateIrreducible
import O53MixedBandWitness

namespace MAIS.O53
open scoped BigOperators RealInnerProductSpace
variable {G : Type*} [Group G] [Fintype G] {I : Type*}

noncomputable def actualOrbitBlocks (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ)) :
    I → Submodule ℝ (PhysicalWeights G) :=
  fun i => asPhysical (orbitRealCoeffSpan (ρ i))

theorem actualOrbitBlocks_orthogonal (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) {x : PhysicalWeights G} (hx : x ∈ actualOrbitBlocks dim ρ i) :
    x ∈ (actualOrbitBlocks dim ρ j)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨z,hz,rfl⟩ := hy
  letI := simple i
  letI := simple j
  have h0 := distinct_conjugacy_orbit_real_spaces_orthogonal
    (ρ i) (ρ j) (distinct i j ne) (distinctConj i j ne) hf hz
  simpa [PiLp.inner_apply,Real.inner_apply,mul_comm] using h0

theorem centered_unit_in_physical_orbit (σ : Representation ℂ G (Fin d → ℂ))
    {f : G → ℝ} (hf : f ∈ orbitRealCoeffSpan σ) (hn : f ≠ 0)
    (hc : ∑ g, f g = 0) :
    ∃ x : PhysicalWeights G, x ∈ asPhysical (orbitRealCoeffSpan σ) ∧
      ‖x‖ = 1 ∧ (∑ g, x g) = 0 := by
  let z := WithLp.toLp (2 : ENNReal) f
  have nz : z ≠ 0 := by
    intro h
    apply hn
    exact congrArg (WithLp.ofLp) h
  let k := ‖z‖⁻¹
  refine ⟨k • z, ?_, ?_, ?_⟩
  · have m : z ∈ asPhysical (orbitRealCoeffSpan σ) := ⟨f,hf,rfl⟩
    exact (asPhysical _).smul_mem k m
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr nz
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_mul_cancel₀ hpos.ne'
  · change ∑ g, k * f g = 0
    rw [← Finset.mul_sum,hc,mul_zero]

theorem actual_orbit_family_mixed_and_band_witnesses [DecidableEq I] (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) {f g : G → ℝ}
    (hf : f ∈ orbitRealCoeffSpan (ρ i)) (hg : g ∈ orbitRealCoeffSpan (ρ j))
    (fn : f ≠ 0) (gn : g ≠ 0) (fc : ∑ x, f x = 0) (gc : ∑ x, g x = 0)
    (δ₁ δ₂ : ℝ) (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let U := actualOrbitBlocks dim ρ
    (∃ w : G → ℝ, 0 < totalEnergy w (fun _ => 0) (fun _ => 0) ∧
      ∀ k, blockEnergy (U k) w (fun _ => 0) (fun _ => 0) <
        (1-δ₂)*totalEnergy w (fun _ => 0) (fun _ => 0)) ∧
    (∃ w : G → ℝ, totalEnergy w (fun _ => 0) (fun _ => 0) = 1 ∧
      (1-δ₂) < blockEnergy (U i) w (fun _ => 0) (fun _ => 0) ∧
      blockEnergy (U i) w (fun _ => 0) (fun _ => 0) < (1-δ₁)) := by
  obtain ⟨x,xi,hx,cx⟩ := centered_unit_in_physical_orbit (ρ i) hf fn fc
  obtain ⟨y,yj,hy,cy⟩ := centered_unit_in_physical_orbit (ρ j) hg gn gc
  let U := actualOrbitBlocks dim ρ
  have xp : ∀ k, k ≠ i → x ∈ (U k)ᗮ :=
    fun _ h => actualOrbitBlocks_orthogonal dim ρ simple distinct distinctConj h.symm xi
  have yp : ∀ k, k ≠ j → y ∈ (U k)ᗮ :=
    fun _ h => actualOrbitBlocks_orthogonal dim ρ simple distinct distinctConj h.symm yj
  exact ⟨strict_mixed_witness_for_every_block U ne x y hx hy cx cy xi yj xp yp δ₂ h₂,
    strict_purity_band_witness U ne x y hx hy cx cy xi yj xp yp δ₁ δ₂ h₁ h₁₂ h₂⟩

#print axioms actualOrbitBlocks_orthogonal
#print axioms actual_orbit_family_mixed_and_band_witnesses
end MAIS.O53
