import O53OrderUniformHits
import O53OrderUniformDeterministicGram
open MeasureTheory Set
open scoped BigOperators ENNReal Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem original_gaussian_early_gram_all_widths_by_order :
    let B := orderAnchorClock (Fintype.card G)
    let α := orderAnchorAlpha (Fintype.card G)
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
          Bad ≤ ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) ∧
        ∀ x ∉ Bad, ∀ (θ : ℝ → Fin m → Neuron G) (T : ℝ), 0 ≤ T →
          (∀ i, packedNeuron (θ 0) i = embedRawTriple (x i)) →
          (∀ i t, t ∈ Icc 0 T → HasDerivAt
            (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
          (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
          ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
          (∀ t ∈ Icc 0 T, (∫ v in 0..t, fullResidual (θ v)) ≤ B/τ) →
          ∀ t ∈ Icc 0 T, τ^4 * ((3*((m:ℝ)*α)) * (fullResidual (θ t))^2) ≤
            2*(Fintype.card G : ℝ)^5 * originalSpeedSq (θ t) := by
  classical
  intro B α
  let r := uniformAnchorRadius (Fintype.card G)/2
  let C : ℝ := 3
  have hα : 0 < α := orderAnchorAlpha_pos _
  have H := original_early_speed_birth_all_widths_by_order (G := G)
  obtain ⟨p,hp,hProb⟩ := gaussian_order_uniform_hits (G := G)
  refine ⟨p,hp,?_⟩
  intro τ m hτ hm
  let S (j : G × G × Bool) := scaleTriple τ '' pairedBirthFamily (fun _ _ => r) (fun _ _ => r) C j
  let Bad := {x : Fin m → RawTriple G | ∃ j, coreHitCount (S j) m x < (m:ℝ)*α}
  refine ⟨Bad,hProb τ hτ.ne' m hm,?_⟩
  intro x good θ T hT hx flow hv hc budget
  let z (i : Fin m) := τ⁻¹ • embedRawTriple (x i)
  let hits (j : G × G × Bool) := anchorHitSet (S j) m x
  have hcj (j : G × G × Bool) : (m:ℝ)*α ≤ ((hits j).card : ℝ) := by
    rw [← core_count_is_filtered_card]
    exact le_of_not_gt (fun h => good ⟨j,h⟩)
  have pos : 0 < (m:ℝ)*α := mul_pos (by exact_mod_cast hm) hα
  have hne (j : G × G × Bool) : (hits j).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast pos.trans_le (hcj j)
  have he (i : Fin m) : packedNeuron (θ 0) i = τ • z i := by
    rw [hx i]
    simp [z,smul_smul,mul_inv_cancel₀ hτ.ne']
  apply H m θ τ T z ((m:ℝ)*α) (fun a b => hits (a,b,true)) (fun a b => hits (a,b,false))
    hτ hT he flow hv hc budget pos.le
  · intro a b
    exact ⟨hne _,hne _,hcj _,hcj _⟩
  · intro a b i hi
    have mem : x i ∈ scaleTriple τ '' anchorBirthCore (pairedAnchor a b 1) r C := by
      change x i ∈ S (a,b,true)
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨hn,hC',hball⟩ := scaled_anchor_birth_coordinates τ hτ.ne' _ _ _ mem
    exact ⟨hn,hC'.le,hball⟩
  · intro a b i hi
    have mem : x i ∈ scaleTriple τ '' anchorBirthCore (pairedAnchor a b (-1)) r C := by
      change x i ∈ S (a,b,false)
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨hn,hC',hball⟩ := scaled_anchor_birth_coordinates τ hτ.ne' _ _ _ mem
    exact ⟨hn,hC'.le,hball⟩

#print axioms original_gaussian_early_gram_all_widths_by_order
end
end MAIS.O53
