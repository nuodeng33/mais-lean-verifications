import O53OriginalGlobalNonzero

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Group G]

omit [DecidableEq G] in
theorem gaussian_flat_zero_null (τ : ℝ) (hp : 0 < τ) (m : ℕ) (hm : 0 < m) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    μ {x : Fin m → RawTriple G | packFlat (sampleBornNeuron x) = 0} = 0 := by
  intro μ
  let v := standardizedVariance τ
  let μ₁ := originalIndependentGaussianTriple (G:=G) v
  let i : Fin m := ⟨0,hm⟩
  let j : Fin 3 × G := (0,1)
  let : IsProbabilityMeasure μ₁ := by unfold μ₁ originalIndependentGaussianTriple gaussianChannel; infer_instance
  have positive : v ≠ 0 := by
    intro h
    have e := congrArg (fun q : ℝ≥0 => (q:ℝ)) h
    change τ^2 = 0 at e
    exact (pow_pos hp 2).ne' e
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal positive
  have mp := (gaussian_born_coordinate_preserving v j).comp
    (measurePreserving_eval (fun _ : Fin m => μ₁) i)
  have zero : μ ((fun x : Fin m → RawTriple G => bornEnergyCoordinate j (x i)) ⁻¹' {0}) = 0 := by
    rw [show μ ((fun x : Fin m → RawTriple G => bornEnergyCoordinate j (x i)) ⁻¹' {0}) =
      gaussianReal 0 v {0} from mp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    simp
  apply le_antisymm ?_ bot_le
  change μ {x : Fin m → RawTriple G | packFlat (sampleBornNeuron x) = 0} ≤ 0
  rw [←zero]
  apply measure_mono
  intro x hx
  have e := congrArg (fun y : FlatState m G => y (i,j)) hx
  simpa [packFlat,packedNeuron,sampleBornNeuron,bornEnergyCoordinate] using e

variable {m : ℕ}
theorem original_flat_residual_continuous :
    Continuous (fun z : FlatState m G => fullResidual (flatNeuron z)) := by
  unfold fullResidual
  exact (continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ =>
    continuous_const.sub (smooth_prob a b (a*b)).continuous))).div_const _

theorem original_flat_margin_mass_continuous :
    Continuous (fun z : FlatState m G => exactSignedMarginMass (flatNeuron z)) := by
  unfold exactSignedMarginMass
  exact (continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ =>
    continuous_finsetSum _ (fun c _ => (smooth_prob a b c).continuous.mul
      ((smooth_logit a b (a*b)).continuous.sub (smooth_logit a b c).continuous))))).div_const _

theorem training_lintegral_of_uniform_cutoffs (f : ℝ → ℝ) (C : ℝ)
    (cont : ContinuousOn f (Ici 0)) (nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (bound : ∀ T ≥ 0, (∫ t in 0..T, f t) ≤ C) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal C := by
  let s : ℕ → Set ℝ := fun n => Ioc 0 (n:ℝ)
  have cover : (⋃ n, s n) = Ioi 0 := by
    ext t
    simp only [mem_iUnion, s, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n,h,_⟩
      exact h
    · intro h
      exact ⟨⌈t⌉₊,h,Nat.le_ceil _⟩
  have hd : Directed (· ⊆ ·) s := by
    intro i j
    exact ⟨max i j, fun _ ht => ⟨ht.1,ht.2.trans (by exact_mod_cast le_max_left i j)⟩,
      fun _ ht => ⟨ht.1,ht.2.trans (by exact_mod_cast le_max_right i j)⟩⟩
  rw [← cover, setLIntegral_iUnion_of_directed _ hd]
  apply iSup_le
  intro n
  have hn : (0:ℝ) ≤ n := by positivity
  have c := (cont.mono (show Icc 0 (n:ℝ) ⊆ Ici 0 from fun _ ht => ht.1)).intervalIntegrable_of_Icc (μ := volume) hn
  have fi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 c
  have fn : 0 ≤ᵐ[volume.restrict (s n)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => nonneg t ht.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal fi fn, ← intervalIntegral.integral_of_le hn]
  exact ENNReal.ofReal_le_ofReal (bound _ hn)

/-- One original, existing trajectory simultaneously satisfies the residual
budget at every finite horizon outside a birth event with the same bound. -/
theorem original_gaussian_global_training_budget :
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m → 1 < Fintype.card G →
        let M := κ*(m:ℝ)*τ^3/2
        Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
        2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ M →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
          termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) ∧
          (∀ T ≥ 0, (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          (∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))) ≤
            ENNReal.ofReal ((5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) := by
  obtain ⟨B,κ,hB,hκ,p,hp,H⟩ := original_gaussian_finite_training_budget (G:=G)
  refine ⟨B,κ,hB,hκ,p,hp,?_⟩
  intro τ m hτ hm hg M b1 b2
  obtain ⟨Bad,hBad,good⟩ := H τ m hτ hm hg b1 b2
  let Zero := {x : Fin m → RawTriple G | packFlat (sampleBornNeuron x) = 0}
  refine ⟨Bad ∪ Zero,?_,?_⟩
  · exact (measure_union_le Bad Zero).trans (by simpa [Zero,gaussian_flat_zero_null τ hτ m hm] using hBad)
  intro x hx
  have hnx : packFlat (sampleBornNeuron x) ≠ 0 := fun e => hx (Or.inr e)
  obtain ⟨z,h0,hd⟩ := original_flat_global_flow_at (packFlat (sampleBornNeuron x)) hg
  let θ := fun t => flatNeuron (z t)
  have init : θ 0 = sampleBornNeuron x := by simp [θ,h0,flat_neuron_roundtrip]
  have flow (t : ℝ) (ht : 0 ≤ t) (i : Fin m) : HasDerivAt
      (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t := by
    have D := (flatBlock i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    rw [show (⇑(flatBlock i) ∘ z) = (fun v => packedNeuron (θ v) i) from
      funext (fun v => flat_block_eq (z v) i),flat_block_velocity] at D
    exact D
  refine ⟨θ,init,flow,?_⟩
  have bound (T : ℝ) (hT : 0 ≤ T) :
      (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ := by
    have cz : ContinuousOn z (Icc 0 T) := HasDerivAt.continuousOn (fun t ht => hd t ht.1)
    have vel (i : Fin m) : ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T) := by
      simp only [θ,← flat_block_velocity]
      exact (flatBlock i).continuous.comp_continuousOn (original_flat_velocity_contDiff.continuous.comp_continuousOn cz)
    exact good x (fun hx' => hx (Or.inl hx')) θ T hT
      (fun i => by rw [init]; rfl)
      (fun i t ht => flow t ht.1 i) vel
      (original_flat_residual_continuous.comp_continuousOn cz)
      (original_flat_margin_mass_continuous.comp_continuousOn cz)
      (fun t _ => (original_loss_and_residual_positive (θ t) hg).1)
      (fun t ht => original_flow_radius_pos_of_flat_ne_zero (z t)
        (original_flat_flow_ne_zero z hd (h0.symm ▸ hnx) t ht.1))
  refine ⟨bound,training_lintegral_of_uniform_cutoffs _ _ ?_ ?_ bound⟩
  · exact original_flat_residual_continuous.comp_continuousOn
      (HasDerivAt.continuousOn (fun t ht => hd t ht))
  · exact fun t _ => (original_loss_and_residual_positive (θ t) hg).2.le

#print axioms gaussian_flat_zero_null
#print axioms original_gaussian_global_training_budget
end
end MAIS.O53
