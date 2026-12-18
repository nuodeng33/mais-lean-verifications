import O53OriginalCorollaryTools

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section

def WidthProbabilityConverges {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) (Z : ∀ m, X m → ℝ) (c : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → Tendsto (fun m => μ m {x | e ≤ |Z m x-c|}) atTop (𝓝 0)

theorem width_probability_finite_sum {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    {I : Type*} [Fintype I] (μ : ∀ m, Measure (X m))
    (Z : I → ∀ m, X m → ℝ) (c : I → ℝ)
    (conv : ∀ i, WidthProbabilityConverges μ (Z i) (c i)) :
    WidthProbabilityConverges μ (fun m x => ∑ i, Z i m x) (∑ i, c i) := by
  intro e he
  let r := e/((Fintype.card I : ℝ)+1)
  have hr : 0 < r := div_pos he (by positivity)
  let A (i : I) (m : ℕ) := {x | r ≤ |Z i m x-c i|}
  have lim : Tendsto (fun m => ∑ i, μ m (A i m)) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa using (tendsto_finsetSum (s:=Finset.univ)
      (fun i _ => conv i r hr))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le)
  intro m
  calc
    _ ≤ μ m (⋃ i, A i m) := by
      apply measure_mono
      intro x hx
      by_contra H
      have H' (i : I) : |Z i m x-c i| ≤ r :=
        le_of_lt (lt_of_not_ge (fun h => H (mem_iUnion.mpr ⟨i,h⟩)))
      have ha := Finset.abs_sum_le_sum_abs (fun i => Z i m x-c i) Finset.univ
      have hb : (∑ i, |Z i m x-c i|) ≤ ∑ _i : I, r :=
        Finset.sum_le_sum (fun i _ => H' i)
      have hc : (∑ _i : I, r) < e := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
        dsimp [r]
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      change e ≤ |(∑ i, Z i m x) - (∑ i, c i)| at hx
      apply (not_lt_of_ge hx)
      rw [← Finset.sum_sub_distrib]
      exact (ha.trans hb).trans_lt hc
    _ ≤ ∑ i, μ m (A i m) := by simpa only [tsum_fintype] using measure_iUnion_le (μ:=μ m) (fun i => A i m)

theorem width_probability_neg {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) (Z : ∀ m, X m → ℝ) (c : ℝ)
    (h : WidthProbabilityConverges μ Z c) :
    WidthProbabilityConverges μ (fun m x => -Z m x) (-c) := by
  intro e he
  have eq (m : ℕ) (x : X m) : |-Z m x - -c| = |Z m x-c| := by
    rw [show -Z m x - -c = -(Z m x-c) by ring,abs_neg]
  simpa only [eq] using h e he

theorem width_probability_sub {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) (Z W : ∀ m, X m → ℝ) (c d : ℝ)
    (h : WidthProbabilityConverges μ Z c) (h' : WidthProbabilityConverges μ W d) :
    WidthProbabilityConverges μ (fun m x => Z m x-W m x) (c-d) := by
  let A : Bool → ∀ m, X m → ℝ
    | false => Z
    | true => fun m x => -W m x
  let b : Bool → ℝ := fun k => if k then -d else c
  have hA : ∀ k, WidthProbabilityConverges μ (A k) (b k) := by
    intro k
    cases k
    · exact h
    · exact width_probability_neg μ W d h'
  simpa [A,b,Fintype.sum_bool,sub_eq_add_neg,add_comm] using width_probability_finite_sum μ A b hA

#print axioms width_probability_finite_sum
#print axioms width_probability_sub
end
end MAIS.O53
