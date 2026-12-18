import O34RegularCoercivity
import Mathlib.Analysis.SpecificLimits.Basic
namespace O34
noncomputable section
open Set Filter Metric
open scoped Topology

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def stepGauge (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (d : ℝ) (h : Fin 3 → ℝ) : ℝ :=
  finitePairGauge (baseV g a b) (baseV g (a+d*h 0) (stepChild b d h))

def chartSlope (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (h : Fin 3 → ℝ) : ℝ :=
  zeroSupport (baseV g a b) (forwardJac g a b h)/4

theorem uniform_realized_chart_lower (g : Bool → Bool → ℝ) {l a : ℝ} (b : Bool → ℝ)
    (hl : 0 < l)
    (hp : ∃ i, 0 < baseV g a b i) (hn : ∃ i, baseV g a b i < 0)
    {c k : ℝ} (hk : k < c)
    (hmin : ∀ h, forwardTangent l a b h → ‖h‖ = 1 → c ≤ chartSlope g a b h) :
    ∃ e > 0, ∀ (d : ℝ) (h : Fin 3 → ℝ), 0 < d → d < e → ‖h‖ = 1 →
      ForwardFeasible l (a+d*h 0) (stepChild b d h) → k*d ≤ stepGauge g a b d h := by
  classical
  by_contra! H
  have hpos (n : ℕ) : 0 < (1:ℝ)/(↑n+1) := by positivity
  choose d h hd hde hunit hf hbad using fun n : ℕ => H (1/(↑n+1)) (hpos n)
  have hdlim : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (hd n).le) (fun n => (hde n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : IsCompact (sphere (0 : Fin 3 → ℝ) 1) := isCompact_sphere _ _
  have hmem (n : ℕ) : h n ∈ sphere (0 : Fin 3 → ℝ) 1 := by simpa [dist_eq_norm] using hunit n
  obtain ⟨u,hu,φ,hφ,hlim⟩ := hS.isSeqCompact hmem
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have Hf : ∀ᶠ n in atTop, 0 < d (φ n) ∧
    ForwardFeasible l (a+d (φ n)*h (φ n) 0) (stepChild b (d (φ n)) (h (φ n))) :=
    Eventually.of_forall fun n => ⟨hd _,hf _⟩
  have ht : forwardTangent l a b u := scaled_feasible_limit_tangent b hl (d ∘ φ) (h ∘ φ) u
    (hdlim.comp hφlim) hlim Hf
  have hunn : ‖u‖ = 1 := by simpa [dist_eq_norm] using hu
  have Hn := forward_chart_normalized_limit g a b (d ∘ φ) (h ∘ φ) u hp hn
    (hdlim.comp hφlim) hlim (Eventually.of_forall fun n => (hd (φ n)).ne')
  have Hd : Tendsto (fun n => stepGauge g a b (d (φ n)) (h (φ n))/d (φ n))
      atTop (𝓝 (chartSlope g a b u)) := by
    convert Hn using 1
    funext n
    simp [Function.comp_def,stepGauge,abs_of_pos (hd (φ n))]
  have hle : chartSlope g a b u ≤ k := le_of_tendsto Hd (Eventually.of_forall fun n =>
    (div_le_iff₀ (hd (φ n))).2 (hbad (φ n)).le)
  exact (not_lt_of_ge ((hmin u ht hunn).trans hle)) hk

theorem regular_local_coercivity_realized (g : Bool → Bool → ℝ) {l a : ℝ} {b : Bool → ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hbase : ForwardFeasible l a b)
    (hp : ∃ x y, 0 < g x y) (hn : ∃ x y, g x y < 0)
    (hd0 : g false true-g false false ≠ 0) (hd1 : g true true-g true false ≠ 0)
    (he : ∃ y, g true y-g false y ≠ 0) :
    ∃ k > 0, ∃ e > 0, ∀ d h, 0 < d → d < e → ‖h‖ = 1 →
      ForwardFeasible l (a+d*h 0) (stepChild b d h) → k*d ≤ stepGauge g a b d h := by
  obtain ⟨u,_,_,hpos,hmin⟩ := regular_forward_min_unit_slope g l a b hbase h3 hp hn hd0 hd1 he
  obtain ⟨x,y,hxy⟩ := hp
  obtain ⟨x',y',hxy'⟩ := hn
  let c := chartSlope g a b u
  have hc : 0 < c := hpos
  exact ⟨c/2,by linarith, uniform_realized_chart_lower g b hl
    ⟨(hard x,hard y),by simpa using hxy⟩ ⟨(hard x',hard y'),by simpa using hxy'⟩
    (show c/2 < c by linarith) hmin⟩

/-- A ray along a unit tangent of slope c gives explicit identified
displacements δ/(c+η) for every sufficiently small positive δ_n. -/
theorem radius_lower_ray_sequence (g : Bool → Bool → ℝ) {l a : ℝ} {b : Bool → ℝ}
    (hbase : ForwardFeasible l a b) {u : Fin 3 → ℝ} (hu : forwardTangent l a b u)
    (hp : ∃ i, 0 < baseV g a b i) (hn : ∃ i, baseV g a b i < 0)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ n in atTop, 0 < δ n)
    (η : ℝ) (hη : 0 < η) (hc : 0 ≤ chartSlope g a b u) :
    ∀ᶠ n in atTop,
      let d := δ n/(chartSlope g a b u+η)
      ForwardFeasible l (a+d*u 0) (stepChild b d u) ∧ stepGauge g a b d u ≤ δ n := by
  let c := chartSlope g a b u
  let d : ℕ → ℝ := fun n => δ n/(c+η)
  have hpos : 0 < c+η := add_pos_of_nonneg_of_pos hc hη
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hδ.div_const (c+η)
  have hd0 : ∀ᶠ n in atTop, 0 < d n := hδ0.mono fun n h => div_pos h hpos
  have hne : ∀ᶠ n in atTop, d n ≠ 0 := hd0.mono fun _ h => h.ne'
  have Hn := forward_chart_normalized_limit g a b d (fun _ => u) u hp hn hd tendsto_const_nhds hne
  have H : Tendsto (fun n => stepGauge g a b (d n) u / |d n|) atTop (𝓝 c) := Hn
  have hg := (tendsto_order.1 H).2 (c+η) (by linarith)
  obtain ⟨e,he,He⟩ := forward_tangent_realized_ray hbase hu
  have hsmall := (tendsto_order.1 hd).2 e he
  filter_upwards [hd0,hsmall,hg] with n h0 hsm hg'
  change ForwardFeasible l (a+d n*u 0) (stepChild b (d n) u) ∧ stepGauge g a b (d n) u ≤ δ n
  refine ⟨He _ h0.le hsm,?_⟩
  rw [abs_of_pos h0] at hg'
  have hb := (div_lt_iff₀ h0).mp hg'
  have hh : d n*(c+η) = δ n := div_mul_cancel₀ _ hpos.ne'
  linarith only [hb,hh]

#print axioms regular_local_coercivity_realized
#print axioms radius_lower_ray_sequence
end
end O34
