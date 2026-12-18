import O53OrderUniformGaussianCore
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option maxHeartbeats 400000
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem orderAnchorProb_le_one (n : ℕ) : orderAnchorProb n ≤ 1 := by
  unfold orderAnchorProb scalarAnchorProb
  have h : gaussianReal 0 1 (Ioo (-orderAnchorEps n) (orderAnchorEps n)) ≤ 1 := calc
    _ ≤ gaussianReal 0 1 univ := measure_mono (subset_univ _)
    _ = _ := measure_univ
  exact (pow_le_pow_left' ((min_le_left _ _).trans h) _).trans_eq (one_pow _)

def orderAnchorAlpha (n : ℕ) : ℝ := (orderAnchorProb n).toReal/2

theorem orderAnchorAlpha_pos (n : ℕ) : 0 < orderAnchorAlpha n :=
  half_pos (ENNReal.toReal_pos (orderAnchorProb_pos n).ne'
    (ne_of_lt ((orderAnchorProb_le_one n).trans_lt ENNReal.one_lt_top)))

private theorem order_scaled_core_measurable (τ : ℝ) (hτ : τ ≠ 0)
    {S : Set (RawTriple G)} (hS : MeasurableSet S) :
    MeasurableSet (scaleTriple τ '' S) := by
  let f : RawTriple G → RawTriple G := scaleTriple τ
  let e : RawTriple G → RawTriple G := scaleTriple τ⁻¹
  have undo (a : RawTriple G) : e (f a) = a := by
    rcases a with ⟨u,v,w⟩
    have H (k : G → ℝ) : scaleChannel τ⁻¹ (scaleChannel τ k) = k := by
      funext i
      change τ⁻¹ * (τ * k i) = k i
      rw [← mul_assoc,inv_mul_cancel₀ hτ,one_mul]
    simp only [e,f,scaleTriple,Prod.map,H]
  have redo (a : RawTriple G) : f (e a) = a := by
    rcases a with ⟨u,v,w⟩
    have H (k : G → ℝ) : scaleChannel τ (scaleChannel τ⁻¹ k) = k := by
      funext i
      change τ * (τ⁻¹ * k i) = k i
      rw [← mul_assoc,mul_inv_cancel₀ hτ,one_mul]
    simp only [e,f,scaleTriple,Prod.map,H]
  change MeasurableSet (f '' S)
  have eq : f '' S = e ⁻¹' S := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      simpa only [Set.mem_preimage,undo] using hb
    · intro h
      exact ⟨e a,h,redo a⟩
  rw [eq]
  have mf : Measurable (scaleChannel (G:=G) τ⁻¹) :=
    Measurable.of_eval (fun i => measurable_const.mul (measurable_pi_apply i))
  exact hS.preimage (mf.prodMap (mf.prodMap mf))


/-- Actual scaled joint product Gaussian, using the same single
order-dependent rate for every pair and sign. -/
theorem gaussian_order_uniform_hits :
    let n := Fintype.card G
    let S (j : G × G × Bool) := pairedBirthFamily
      (fun _ _ => uniformAnchorRadius n/2) (fun _ _ => uniformAnchorRadius n/2) 3 j
    ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ), τ ≠ 0 → ∀ m : ℕ, 0 < m →
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
        {x | ∃ j, coreHitCount (scaleTriple τ '' S j) m x < m*orderAnchorAlpha n} ≤
          ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) := by
  intro n S
  let μ := originalIndependentGaussianTriple (G:=G) 1
  let p (j : G × G × Bool) := μ.real (S j)
  letI : IsProbabilityMeasure μ := by
    unfold μ originalIndependentGaussianTriple gaussianChannel
    infer_instance
  have prob (j : G × G × Bool) : orderAnchorProb n ≤ μ (S j) := by
    rcases j with ⟨a,b,s⟩
    cases s
    · exact order_anchor_core_measure a b (-1) (Or.inr rfl)
    · exact order_anchor_core_measure a b 1 (Or.inl rfl)
  have pmin (j : G × G × Bool) : (orderAnchorProb n).toReal ≤ p j :=
    ENNReal.toReal_mono (measure_ne_top μ _) (prob j)
  have hp (j : G × G × Bool) : 0 < p j := by
    have h := orderAnchorAlpha_pos n
    unfold orderAnchorAlpha at h
    linarith [pmin j]
  refine ⟨p,hp,?_⟩
  intro τ hτ m hm
  let ν := originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)
  letI : IsProbabilityMeasure ν := by
    unfold ν originalIndependentGaussianTriple gaussianChannel
    infer_instance
  let T j := scaleTriple τ '' S j
  let A (j : G × G × Bool) := {x | coreHitCount (T j) m x < ↑m * p j / 2}
  calc
    _ ≤ (independentSamples ν m) (⋃ j, A j) := by
      apply measure_mono
      rintro x ⟨j,hj⟩
      refine mem_iUnion.mpr ⟨j,hj.trans_le ?_⟩
      change (m:ℝ)*orderAnchorAlpha n ≤ (m:ℝ)*p j/2
      unfold orderAnchorAlpha
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pmin j) (Nat.cast_nonneg m)) (show (0:ℝ) ≤ 2 by norm_num)
    _ ≤ ∑ j, (independentSamples ν m) (A j) := by
      simpa only [tsum_fintype] using measure_iUnion_le (μ:=independentSamples ν m) A
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have ho : IsOpen (S j) := by
        rcases j with ⟨a,b,s⟩
        cases s <;> simp [S,pairedBirthFamily,anchorBirthCore_open]
      have eq : ν.real (T j) = p j := congrArg ENNReal.toReal
        (scaled_gaussian_core_probability_for_any_measurable_core τ hτ _ ho.measurableSet)
      have main := independent_core_count_shortfall_bound ν
        (order_scaled_core_measurable τ hτ ho.measurableSet) m hm (eq.symm ▸ hp j)
      let P (c : ℝ) : Prop :=
        (independentSamples ν m) {x | coreHitCount (T j) m x < (m:ℝ)*c/2} ≤
          ENNReal.ofReal (4*(1-c)/((m:ℝ)*c))
      have w : P (ν.real (T j)) := main
      exact (congrArg P eq).mp w
#print axioms gaussian_order_uniform_hits
end
end MAIS.O53
