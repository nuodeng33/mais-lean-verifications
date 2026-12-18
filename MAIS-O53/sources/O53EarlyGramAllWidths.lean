import O53GaussianEarlyGram
open MeasureTheory Set
open scoped BigOperators ENNReal Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem paired_anchor_all_widths :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (n : ℕ) (q : G → G → G → ℝ) (z : Fin n → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin n)),
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      (3*s) * wrongSq q ≤ 2*(Fintype.card G : ℝ)^2 *
        ∑ i : Fin n, ‖weightedMargins q (z i)‖^2 := by
  classical
  obtain ⟨rp,rm,hpos,H⟩ := paired_anchor_neighborhoods (G := G)
  refine ⟨rp,rm,hpos,?_⟩
  intro n q z s hp hm hs hcounts hpN hmN
  let f : Fin n → ℝ := fun i => ‖weightedMargins q (z i)‖^2
  have hf : ∀ i, 0 ≤ f i := fun _ => sq_nonneg _
  choose up hup hupmin using fun a b => (hp a b).exists_min_image f (hcounts a b).1
  choose um hum hummin using fun a b => (hm a b).exists_min_image f (hcounts a b).2.1
  have hneigh := H q (fun a b => z (up a b)) (fun a b => z (um a b))
    (fun a b => ⟨hpN _ _ _ (hup a b), hmN _ _ _ (hum a b)⟩)
  change 3 * wrongSq q ≤ ∑ a : G, ∑ b : G, (f (up a b)+f (um a b)) at hneigh
  have lower (I : Finset (Fin n)) (i : Fin n) (hsI : s ≤ (I.card : ℝ)) (hi : ∀ j ∈ I, f i ≤ f j) :
      s * f i ≤ ∑ j ∈ I, f j := by
    calc
      _ ≤ (I.card : ℝ) * f i := mul_le_mul_of_nonneg_right hsI (hf i)
      _ = ∑ _j ∈ I, f i := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hi
  change _ ≤ _ * ∑ i : Fin n, f i
  calc
    (3*s)*wrongSq q = s*(3*wrongSq q) := by ring
    _ ≤ s * (∑ a : G, ∑ b : G, (f (up a b)+f (um a b))) :=
      mul_le_mul_of_nonneg_left hneigh hs
    _ ≤ ∑ a : G, ∑ b : G, ((∑ i ∈ hp a b, f i) + (∑ i ∈ hm a b, f i)) := by
      simp only [Finset.mul_sum,mul_add]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (lower _ _ (hcounts a b).2.2.1 (hupmin a b))
        (lower _ _ (hcounts a b).2.2.2 (hummin a b))
    _ ≤ ∑ _a : G, ∑ _b : G, ((∑ i : Fin n, f i) + (∑ i : Fin n, f i)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hf i))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

theorem original_speed_gram_all_widths :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (m : ℕ) (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      τ^4 * ((3*s) * wrongSq (originalWrongWeights θ)) ≤
        2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ := by
  obtain ⟨rp,rm,hpos,H⟩ := paired_anchor_all_widths (G := G)
  refine ⟨rp,rm,hpos,?_⟩
  intro m θ τ z s hp hm E hs hcounts hpN hmN
  have hb := H m (originalWrongWeights θ) z s hp hm hs hcounts hpN hmN
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ τ^4)).trans
  apply le_of_eq
  have Eh : originalSpeedSq θ = τ^4 *
      ∑ i, ‖weightedMargins (originalWrongWeights θ) (z i)‖^2 := by
    unfold originalSpeedSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actual_velocity_weighted,E i,weighted_margins_scale,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg τ)]
    ring
  rw [Eh]; ring

theorem original_residual_speed_all_widths :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (m : ℕ) (θ : Fin m → Neuron G) (τ : ℝ) (z : Fin m → JointPhysicalRaw G) (s : ℝ)
        (hp hm : G → G → Finset (Fin m)),
      (∀ i, packedNeuron θ i = τ • z i) →
      0 ≤ s →
      (∀ a b, (hp a b).Nonempty ∧ (hm a b).Nonempty ∧
        s ≤ ((hp a b).card : ℝ) ∧ s ≤ ((hm a b).card : ℝ)) →
      (∀ a b i, i ∈ hp a b → ‖z i - pairedAnchor a b 1‖ < rp a b) →
      (∀ a b i, i ∈ hm a b → ‖z i - pairedAnchor a b (-1)‖ < rm a b) →
      τ^4 * ((3*s) * (fullResidual θ)^2) ≤
        2*(Fintype.card G : ℝ)^5 * originalSpeedSq θ := by
  obtain ⟨rp,rm,hpos,H⟩ := original_speed_gram_all_widths (G := G)
  refine ⟨rp,rm,hpos,?_⟩
  intro m θ τ z s hp hm E hs hcounts hpN hmN
  have H₀ := H m θ τ z s hp hm E hs hcounts hpN hmN
  have H₁ := mul_le_mul_of_nonneg_left (residual_sq_le_original_wrongSq θ)
    (by positivity : 0 ≤ τ^4*(3*s))
  have H₂ := mul_le_mul_of_nonneg_left H₀ (by positivity : 0 ≤ (Fintype.card G : ℝ)^3)
  calc
    _ ≤ τ^4 * (3*s) * ((Fintype.card G : ℝ)^3 * wrongSq (originalWrongWeights θ)) := by
      simpa only [mul_assoc] using H₁
    _ = (Fintype.card G : ℝ)^3 * (τ^4 * ((3*s) * wrongSq (originalWrongWeights θ))) := by ring
    _ ≤ (Fintype.card G : ℝ)^3 * (2*(Fintype.card G : ℝ)^2 * originalSpeedSq θ) := H₂
    _ = _ := by ring

theorem original_early_speed_birth_all_widths [Nonempty G] :
    ∃ rp rm : G → G → ℝ, ∃ B C : ℝ,
      0 < B ∧ 0 < C ∧ (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      (∀ a b, ‖pairedAnchor a b 1‖+rp a b < C ∧
        ‖pairedAnchor a b (-1)‖+rm a b < C) ∧
      ∀ (m : ℕ) (θ : ℝ → Fin m → Neuron G) (τ T : ℝ) (x : Fin m → JointPhysicalRaw G)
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
  obtain ⟨rp,rm,hr,H⟩ := original_residual_speed_all_widths (G := G)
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
  intro m θ τ T x s hp hm hτ hT hx flow hv hc budget hs Hc Hp Hm t ht
  let z (i : Fin m) := τ⁻¹ • packedNeuron (θ t) i
  have e (i : Fin m) : packedNeuron (θ t) i = τ • z i := by
    simp [z,smul_smul,mul_inv_cancel₀ hτ.ne']
  apply H m (θ t) τ z s hp hm e hs Hc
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

theorem original_gaussian_early_gram_all_widths :
    ∃ B α : ℝ, 0 < B ∧ 0 < α ∧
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
  obtain ⟨rp,rm,B,C,hB,hC,hr,hCenters,H⟩ :=
    original_early_speed_birth_all_widths (G := G)
  have hC' (a b : G) : ‖pairedAnchor a b 1‖ < C ∧ ‖pairedAnchor a b (-1)‖ < C :=
    ⟨by linarith [(hCenters a b).1,(hr a b).1],by linarith [(hCenters a b).2,(hr a b).2]⟩
  obtain ⟨α,hα,p,hp,hProb⟩ := gaussian_paired_birth_hits rp rm C hr hC'
  refine ⟨B,α,hB,hα,p,hp,?_⟩
  intro τ m hτ hm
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
  apply H m θ τ T z ((m:ℝ)*α) (fun a b => hits (a,b,true)) (fun a b => hits (a,b,false))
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

open Filter in
theorem original_anchor_failure_bound_tends_to_zero
    (p : G × G × Bool → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun m : ℕ => ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  have h (j : G × G × Bool) :
      Tendsto (fun m : ℕ => (4*(1-p j))/((m:ℝ)*p j)) atTop (𝓝 (0 : ℝ)) := by
    have hden : Tendsto (fun m : ℕ => (m:ℝ)*p j) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hp j)
    exact tendsto_const_nhds.div_atTop hden
  have H (j : G × G × Bool) : Tendsto
      (fun m : ℕ => ENNReal.ofReal ((4*(1-p j))/((m:ℝ)*p j))) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal (h j)
  simpa using tendsto_finsetSum Finset.univ (fun j _ => H j)

#print axioms original_anchor_failure_bound_tends_to_zero
#print axioms original_gaussian_early_gram_all_widths
end
end MAIS.O53
