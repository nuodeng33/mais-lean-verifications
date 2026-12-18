import O34TangentRealization
namespace O34
noncomputable section
open Filter Set
open scoped Topology

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

theorem forwardTangent_closed (l a : ℝ) (b : Bool → ℝ) :
    IsClosed {h : Fin 3 → ℝ | forwardTangent l a b h} := by
  have hbox (x : ℝ) (k : Fin 3) : IsClosed {h : Fin 3 → ℝ | tangentBox l x (h k)} := by
    have he : {h : Fin 3 → ℝ | tangentBox l x (h k)} =
      (⋂ _ : x = l, {h | 0 ≤ h k}) ∩ (⋂ _ : x = 1-l, {h | h k ≤ 0}) := by
      ext h; simp [tangentBox]
    rw [he]
    exact (isClosed_iInter (fun _ => isClosed_le continuous_const (continuous_apply k))).inter
      (isClosed_iInter (fun _ => isClosed_le (continuous_apply k) continuous_const))
  have hgap (i j : Fin 3) (x : ℝ) : IsClosed
      {h : Fin 3 → ℝ | x = l → 0 ≤ h i-h j} := by
    have he : {h : Fin 3 → ℝ | x = l → 0 ≤ h i-h j} =
      ⋂ _ : x = l, {h | 0 ≤ h i-h j} := by ext h; simp
    rw [he]
    exact isClosed_iInter (fun _ => isClosed_le continuous_const
      ((continuous_apply i).sub (continuous_apply j)))
  exact (hbox a 0).inter ((hbox (b false) 1).inter ((hbox (b true) 2).inter
    ((hgap 2 1 (b true-b false)).inter (hgap 1 2 (b false-b true)))))

theorem scaled_feasible_limit_tangent {l a : ℝ} (b : Bool → ℝ) (hl : 0 < l)
    (d : ℕ → ℝ) (h : ℕ → Fin 3 → ℝ) (h₀ : Fin 3 → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hf : ∀ᶠ n in atTop, 0 < d n ∧
      ForwardFeasible l (a+d n*h n 0) (stepChild b (d n) (h n))) :
    forwardTangent l a b h₀ := by
  have hc : Continuous (fun u : Fin 3 → ℝ => u 2-u 1) := by fun_prop
  have h12 : Tendsto (fun n => h n 2-h n 1) atTop (𝓝 (h₀ 2-h₀ 1)) :=
    (hc.tendsto h₀).comp hh
  have hprod : Tendsto (fun n => d n*(h n 2-h n 1)) atTop (𝓝 0) := by
    simpa using hd.mul h12
  have hclose : ∀ᶠ n in atTop, |d n*(h n 2-h n 1)| < 2*l := by
    have H : Tendsto (fun n => |d n*(h n 2-h n 1)|) atTop (𝓝 0) := by simpa using hprod.abs
    exact (tendsto_order.1 H).2 _ (by linarith)
  apply (forwardTangent_closed l a b).mem_of_tendsto hh
  filter_upwards [hf,hclose] with n H H'
  exact tangent_of_local_feasible_step hl H.1 H.2 H'

theorem forward_chart_normalized_limit
    (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (d : ℕ → ℝ) (h : ℕ → Fin 3 → ℝ) (h₀ : Fin 3 → ℝ)
    (hp : ∃ i, 0 < baseV g a b i) (hn : ∃ i, baseV g a b i < 0)
    (hd : Tendsto d atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hne : ∀ᶠ n in atTop, d n ≠ 0) :
    Tendsto (fun n => finitePairGauge (baseV g a b)
      (baseV g (a+d n*h n 0) (stepChild b (d n) (h n)))/|d n|) atTop
      (𝓝 (zeroSupport (baseV g a b) (forwardJac g a b h₀)/4)) := by
  let W := fun n (ij : Profile × Profile) =>
    forwardJac g a b (h n) ij+d n*forwardQuadratic g (h n) ij
  have hw : Tendsto W atTop (𝓝 (forwardJac g a b h₀)) := by
    apply tendsto_pi_nhds.2
    intro i
    have hcJ : Continuous (fun h => forwardJac g a b h i) := by unfold forwardJac; fun_prop
    have hcQ : Continuous (fun h => forwardQuadratic g h i) := by unfold forwardQuadratic; fun_prop
    have hJ := (hcJ.tendsto h₀).comp hh
    have hQ := (hcQ.tendsto h₀).comp hh
    simpa [W] using hJ.add (hd.mul hQ)
  have H := firstOrder_joint_sequence (baseV g a b) (forwardJac g a b h₀)
    d W hp hn hd hw hne
  have he (n : ℕ) : baseV g (a+d n*h n 0) (stepChild b (d n) (h n)) =
      fun i => baseV g a b i+d n*W n i := by
    funext i
    change forward g (a+d n*h n 0) (stepChild b (d n) (h n)) i.1 i.2 =
      forward g a b i.1 i.2+d n*W n i
    unfold stepChild
    rw [forward_taylor_exact]
    dsimp [W]
    ring
  simpa only [he] using H

#print axioms scaled_feasible_limit_tangent
#print axioms forward_chart_normalized_limit
end
end O34
