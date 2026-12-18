import O53OriginalPDFTraining
import O53OriginalPDFEndpoints

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem original_trajectory_unique_nonneg {m : ℕ}
    {f g : ℝ → Fin m → Neuron G} (hf : OriginalTrajectory f)
    (hg : OriginalTrajectory g) (h₀ : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  intro t ht
  have e := flat_window_unique
    (fun s => packFlat (f s)) (fun s => packFlat (g s)) 0 t
    (fun s hs => flat_derivative_of_blocks f s (hf s hs.1))
    (fun s hs => flat_derivative_of_blocks g s (hg s hs.1))
    (Or.inl (congrArg packFlat h₀)) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  simpa only [flat_neuron_roundtrip] using congrArg flatNeuron e

theorem original_sum_at_inner_limits {I : Type*} [Fintype I]
    (f : I → ℝ → ℝ) (x : I → ℝ) (c : ℝ)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (x i)))
    (hcap : ∀ t ≥ 0, ∑ i, f i t ≤ c) :
    ∑ i, x i ≤ c := by
  have h : Tendsto (fun t => ∑ i, f i t) atTop (𝓝 (∑ i, x i)) :=
    tendsto_finsetSum Finset.univ (fun i _ => hf i)
  exact le_of_tendsto h (eventually_ge_atTop (0:ℝ) |>.mono hcap)

theorem original_gap_at_inner_limits
    (f g : ℝ → ℝ) (x y c : ℝ)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (hgap : ∀ t ≥ 0, c ≤ g t-f t) : c ≤ y-x :=
  ge_of_tendsto (hg.sub hf) (eventually_ge_atTop (0:ℝ) |>.mono hgap)

/-- The measure spaces may change with width. A fixed nonzero gap on
high-probability events contradicts convergence in probability to a
constant, even when the inner limits exist only almost surely. -/
theorem moving_measure_fixed_gap_contradiction {X : ℕ → Type*}
    [∀ m, MeasurableSpace (X m)] (μ : ∀ m, Measure (X m))
    [∀ m, IsProbabilityMeasure (μ m)] (Z : ∀ m, X m → ℝ)
    (c η : ℝ) (hη : 0 < η) (ε : ℕ → ℝ≥0∞)
    (hε : Tendsto ε atTop (𝓝 0))
    (gap : ∀ᶠ m : ℕ in atTop, ∃ Bad : Set (X m),
      μ m Bad ≤ ε m ∧ ∀ᵐ x ∂μ m, x ∉ Bad → η ≤ |Z m x-c|)
    (converge : ∀ e : ℝ, 0 < e →
      Tendsto (fun m => μ m {x | e ≤ |Z m x-c|}) atTop (𝓝 0)) : False := by
  have ht := converge η hη
  have e : ∀ᶠ m : ℕ in atTop, (1:ℝ≥0∞) ≤ ε m + μ m {x | η ≤ |Z m x-c|} := by
    filter_upwards [gap] with m H
    obtain ⟨Bad,hB,hGood⟩ := H
    let U : Set (X m) := {x | η ≤ |Z m x-c|}
    let N : Set (X m) := {x | ¬ (x ∉ Bad → η ≤ |Z m x-c|)}
    have hn : μ m N = 0 := by simpa [N,ae_iff] using hGood
    have sub : (univ : Set (X m)) ⊆ (Bad ∪ U) ∪ N := by
      intro x _
      by_cases hN : x ∈ N
      · exact Or.inr hN
      by_cases hb : x ∈ Bad
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr (by exact not_not.mp hN hb))
    calc
      _ = μ m univ := (measure_univ (μ:=μ m)).symm
      _ ≤ μ m ((Bad∪U)∪N) := measure_mono sub
      _ ≤ μ m (Bad∪U)+μ m N := measure_union_le _ _
      _ = μ m (Bad∪U) := by rw [hn,add_zero]
      _ ≤ μ m Bad+μ m U := measure_union_le _ _
      _ ≤ _ := add_le_add hB le_rfl
  have h := ge_of_tendsto (by simpa only [add_zero] using hε.add ht) e
  exact (not_le_of_gt (show (0:ℝ≥0∞)<1 by norm_num)) h

#print axioms original_trajectory_unique_nonneg
#print axioms original_sum_at_inner_limits
#print axioms original_gap_at_inner_limits
#print axioms moving_measure_fixed_gap_contradiction
end
end MAIS.O53
