import O53PhysicalOrbitCones

namespace MAIS.O53
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {G : Type*} [Group G] [Fintype G] {I : Type*}

theorem physical_displacement_le_at_limit {T : Type*} {L : Filter T} [NeBot L]
    (x y : RawTriple G) (traj : T → RawTriple G) (b : ℝ)
    (converges : Tendsto (fun t => embedRawTriple (traj t)) L (𝓝 (embedRawTriple y)))
    (bound : ∀ᶠ t in L, ‖embedRawTriple (traj t) - embedRawTriple x‖ ≤ b) :
    ‖embedRawTriple y - embedRawTriple x‖ ≤ b := by
  have cv := (converges.sub (tendsto_const_nhds (x:=embedRawTriple x))).norm
  exact le_of_tendsto cv bound

theorem gaussian_core_keeps_finite_endpoint {T : Type*} {L : Filter T} [NeBot L]
    (U S : Set (RawTriple G)) (B τ : ℝ)
    (stable : ∀ x ∈ scaleTriple τ '' S, ∀ y : RawTriple G,
      ‖embedRawTriple y - embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ → y ∈ U)
    {x y : RawTriple G} (hx : x ∈ scaleTriple τ '' S) (traj : T → RawTriple G)
    (converges : Tendsto (fun t => embedRawTriple (traj t)) L (𝓝 (embedRawTriple y)))
    (bound : ∀ᶠ t in L, ‖embedRawTriple (traj t) - embedRawTriple x‖ ≤
      8*B*‖embedRawTriple x‖^2/τ) :
    y ∈ U :=
  stable x hx y (physical_displacement_le_at_limit x y traj _ converges bound)

theorem gaussian_motion_certificate_mono {U V : Set (RawTriple G)} {B : ℝ}
    (h : U ⊆ V) (c : GaussianMotionCertificate U B) :
    GaussianMotionCertificate V B := by
  obtain ⟨S,p,so,sn,hp,H⟩ := c
  refine ⟨S,p,so,sn,hp,fun τ hτ => ?_⟩
  obtain ⟨stable,bound⟩ := H τ hτ
  exact ⟨fun x hx y hh => h (stable x hx y hh),bound⟩

theorem orbit_family_gaussian_pure_class [Finite I] (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) (ni : ∃ g, ρ i g ≠ ρ i 1) (nj : ∃ g, ρ j g ≠ ρ j 1)
    (δ : ℝ) (hδ : 0 < δ) (h₂ : δ < 1/2) (B : ℝ) (hB : 0≤B) :
    let U := (actualOrbitBlocks dim ρ) i
    GaussianMotionCertificate {p : RawTriple G | paperPure U δ p.1 p.2.1 p.2.2} B := by
  let U := (actualOrbitBlocks dim ρ) i
  have b := (orbit_family_gaussian_mixture_band dim ρ simple distinct distinctConj
    ne ni nj (δ/2) δ (by linarith) (by linarith) h₂ B hB).2
  have sub : bandOpen U (δ/2) δ ⊆ {p : RawTriple G | paperPure U δ p.1 p.2.1 p.2.2} :=
    fun p hp => (strict_band_region_separates_original_thresholds U (δ/2) δ p hp).1
  exact gaussian_motion_certificate_mono sub b

#print axioms gaussian_core_keeps_finite_endpoint
#print axioms orbit_family_gaussian_pure_class
end MAIS.O53
