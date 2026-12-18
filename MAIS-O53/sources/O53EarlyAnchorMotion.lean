import O53AnchorPhysicalScale
import O53ResidualClockDisplacement
open scoped BigOperators
open Set MeasureTheory
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

/-- The first exit is ruled out on the early clock interval only.
No full-training residual budget is used. -/
theorem original_early_anchor_stays
    (θ : ℝ → Fin m → Neuron G) (i : Fin m) (B τ T C r : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hasFlow : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t)
    (hv : ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T))
    (hp : ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T))
    (budget : ∀ t ∈ Icc 0 T, (∫ s in 0..t, fullResidual (θ s)) ≤ B/τ)
    (x y : JointPhysicalRaw G) (hx : packedNeuron (θ 0) i = τ • x)
    (hnz : 0 < ‖x‖) (hn : ‖x‖ ≤ C) (hbirth : ‖x-y‖ < r/2)
    (hsmall : 32*B*C < 1) (hroom : 8*B*C^2 ≤ r/2) :
    ∀ t ∈ Icc 0 T, ‖τ⁻¹ • packedNeuron (θ t) i - y‖ < r := by
  have hnorm : ‖packedNeuron (θ 0) i‖ = τ * ‖x‖ := by
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
  have hstart : 0 < ‖packedNeuron (θ 0) i‖ := by rw [hnorm]; positivity
  have hguard : 32*(B/τ)*‖packedNeuron (θ 0) i‖ < 1 := by
    rw [hnorm]
    have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 32*B)
    calc
      _ = 32*B*‖x‖ := by field_simp
      _ < 1 := hh.trans_lt hsmall
  have M := actual_neuron_residual_budget_displacement θ i B τ T hT hB hτ
    hasFlow hv hp budget hstart hguard
  intro t ht
  have H : ‖packedNeuron (θ t) i - packedNeuron (θ 0) i‖ ≤
      8*B*‖packedNeuron (θ 0) i‖^2/τ := M t ht
  have ex : τ⁻¹ • packedNeuron (θ 0) i = x := by
    rw [hx,smul_smul,inv_mul_cancel₀ hτ.ne',one_smul]
  have H' : ‖τ⁻¹ • packedNeuron (θ t) i - x‖ ≤ 8*B*C^2 := by
    rw [← ex,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hτ)]
    apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hτ.le)).trans
    rw [hnorm]
    have eq : τ⁻¹ * (8*B*(τ*‖x‖)^2/τ) = 8*B*‖x‖^2 := by field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).mpr hn) (by positivity)
  have htri := dist_triangle (τ⁻¹ • packedNeuron (θ t) i) x y
  simp only [dist_eq_norm] at htri
  linarith [H'.trans hroom]

/-- One clock constant works for every anchor and every width. The width
affects only the number of initial hits, not the permitted motion room. -/
theorem original_early_speed_of_birth_hits [Nonempty G] :
    ∃ rp rm : G → G → ℝ, ∃ B C : ℝ,
      0 < B ∧ 0 < C ∧ (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      (∀ a b, ‖pairedAnchor a b 1‖+rp a b < C ∧
        ‖pairedAnchor a b (-1)‖+rm a b < C) ∧
      ∀ (θ : ℝ → Fin m → Neuron G) (τ T : ℝ) (x : Fin m → JointPhysicalRaw G)
        (s : ℝ) (hp hm : G → G → Finset (Fin m)),
      0 < τ → 0 ≤ T →
      (∀ i, packedNeuron (θ 0) i = τ • x i) →
      (∀ i t, t ∈ Icc 0 T → HasDerivAt
        (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
      (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
      ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (∫ v in 0..t, fullResidual (θ v)) ≤ B/τ) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → 0 < ‖x i‖ ∧ ‖x i‖ ≤ C ∧
        ‖x i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → 0 < ‖x i‖ ∧ ‖x i‖ ≤ C ∧
        ‖x i - pairedAnchor a b (-1)‖ < rm a b) →
      ∀ t ∈ Icc 0 T, τ^4 * ((3*s) * (fullResidual (θ t))^2) ≤
        2*(Fintype.card G : ℝ)^5 * originalSpeedSq (θ t) := by
  obtain ⟨rp,rm,hr,H⟩ := original_residual_speed_of_hits (G := G) (m := m)
  let f : G × G → ℝ := fun ab => min (rp ab.1 ab.2) (rm ab.1 ab.2)
  obtain ⟨ab₀,hmin⟩ := Finite.exists_min f
  let δ := f ab₀
  have hd : 0 < δ := lt_min (hr _ _).1 (hr _ _).2
  have hpδ (a b : G) : δ ≤ rp a b := (hmin (a,b)).trans (min_le_left _ _)
  have hmδ (a b : G) : δ ≤ rm a b := (hmin (a,b)).trans (min_le_right _ _)
  let g : G × G → ℝ := fun ab => max
    (‖pairedAnchor ab.1 ab.2 1‖ + rp ab.1 ab.2/2)
    (‖pairedAnchor ab.1 ab.2 (-1)‖ + rm ab.1 ab.2/2)
  obtain ⟨ab₁,hmax⟩ := Finite.exists_max g
  let C := 1 + g ab₁
  have hC : 0 < C := by
    have h := (le_max_left (‖pairedAnchor ab₁.1 ab₁.2 1‖ + rp ab₁.1 ab₁.2/2)
      (‖pairedAnchor ab₁.1 ab₁.2 (-1)‖ + rm ab₁.1 ab₁.2/2))
    dsimp [C,g] at h ⊢
    linarith [(hr ab₁.1 ab₁.2).1,norm_nonneg (pairedAnchor ab₁.1 ab₁.2 1)]
  let B := min (1/(64*C)) (δ/(16*C^2))
  have hB : 0 < B := by dsimp [B]; exact lt_min (by positivity) (by positivity)
  have hroom : 8*B*C^2 ≤ δ/2 := by
    have h : B ≤ δ/(16*C^2) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 16*C^2)).mp h
    nlinarith
  have hguard : 32*B*C < 1 := by
    have h : B ≤ 1/(64*C) := min_le_left _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 64*C)).mp h
    nlinarith
  refine ⟨fun a b => rp a b/2,fun a b => rm a b/2,B,C,hB,hC,
    fun a b => ⟨by linarith [(hr a b).1],by linarith [(hr a b).2]⟩,?_,?_⟩
  · intro a b
    have p : ‖pairedAnchor a b 1‖ + rp a b/2 ≤ g (a,b) := le_max_left _ _
    have h : ‖pairedAnchor a b (-1)‖ + rm a b/2 ≤ g (a,b) := le_max_right _ _
    have Hmax := hmax (a,b)
    dsimp [C]
    exact ⟨by linarith,by linarith⟩
  intro θ τ T x s hp hm hτ hT hx flow hv hc budget hs Hc Hp Hm t ht
  let z (i : Fin m) := τ⁻¹ • packedNeuron (θ t) i
  have e (i : Fin m) : packedNeuron (θ t) i = τ • z i := by
    simp [z,smul_smul,mul_inv_cancel₀ hτ.ne']
  apply H (θ t) τ z s hp hm e hs Hc
  · intro a b i hi
    obtain ⟨hnz,hn,hb⟩ := Hp a b i hi
    exact original_early_anchor_stays θ i B τ T C (rp a b) hT hB.le hτ hC.le (flow i)
      (hv i) hc budget (x i) (pairedAnchor a b 1) (hx i) hnz hn hb hguard
      (hroom.trans (by linarith [hpδ a b])) t ht
  · intro a b i hi
    obtain ⟨hnz,hn,hb⟩ := Hm a b i hi
    exact original_early_anchor_stays θ i B τ T C (rm a b) hT hB.le hτ hC.le (flow i)
      (hv i) hc budget (x i) (pairedAnchor a b (-1)) (hx i) hnz hn hb hguard
      (hroom.trans (by linarith [hmδ a b])) t ht

#print axioms original_early_speed_of_birth_hits
#print axioms original_early_anchor_stays
end
end MAIS.O53
