import O53GaussianAnchorHits
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_gaussian_early_gram (m : ℕ) :
    ∃ B α : ℝ, 0 < B ∧ 0 < α ∧
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ τ : ℝ, 0 < τ → 0 < m →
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
  obtain ⟨rp,rm,B,C,hB,hC,hr,hCenters,H⟩ :=
    original_early_speed_of_birth_hits (G := G) (m := m)
  have hC' (a b : G) : ‖pairedAnchor a b 1‖ < C ∧ ‖pairedAnchor a b (-1)‖ < C :=
    ⟨by linarith [(hCenters a b).1,(hr a b).1],by linarith [(hCenters a b).2,(hr a b).2]⟩
  obtain ⟨α,hα,p,hp,hProb⟩ := gaussian_paired_birth_hits rp rm C hr hC'
  refine ⟨B,α,hB,hα,p,hp,?_⟩
  intro τ hτ hm
  let S (j : G × G × Bool) := scaleTriple τ '' pairedBirthFamily rp rm C j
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
  apply H θ τ T z ((m:ℝ)*α) (fun a b => hits (a,b,true)) (fun a b => hits (a,b,false))
    hτ hT he flow hv hc budget pos.le
  · intro a b
    exact ⟨hne _,hne _,hcj _,hcj _⟩
  · intro a b i hi
    have mem : x i ∈ scaleTriple τ '' anchorBirthCore (pairedAnchor a b 1) (rp a b) C := by
      change x i ∈ S (a,b,true)
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨hn,hC',hball⟩ := scaled_anchor_birth_coordinates τ hτ.ne' _ _ _ mem
    exact ⟨hn,hC'.le,hball⟩
  · intro a b i hi
    have mem : x i ∈ scaleTriple τ '' anchorBirthCore (pairedAnchor a b (-1)) (rm a b) C := by
      change x i ∈ S (a,b,false)
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨hn,hC',hball⟩ := scaled_anchor_birth_coordinates τ hτ.ne' _ _ _ mem
    exact ⟨hn,hC'.le,hball⟩

#print axioms original_gaussian_early_gram
end
end MAIS.O53
