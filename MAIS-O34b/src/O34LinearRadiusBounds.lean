import O34RadiusTrichotomy

namespace O34
open Filter
open scoped Topology

def TwoSidedLinearRadius (R : ℝ → ℝ) : Prop :=
  ∃ lo hi ε : ℝ, 0<lo ∧ lo≤hi ∧ 0<ε ∧
    ∀ δ, 0<δ → δ<ε → lo*δ≤R δ ∧ R δ≤hi*δ

/-- The sequence formulation used in the radius proof gives the exact
right-neighborhood linear comparison stated in Corollary 9.2. -/
theorem linear_radius_limit_bounds (R : ℝ → ℝ) (hR : LinearRadiusLimit R) :
    TwoSidedLinearRadius R := by
  obtain ⟨c,hc,hlim⟩ := hR
  have uniform : ∃ ε > 0, ∀ δ, 0<δ → δ<ε → (c/2)*δ≤R δ ∧ R δ≤(2*c)*δ := by
    by_contra! H
    have someFail (n : ℕ) : ∃ δ : ℝ, 0<δ ∧ δ<1/(↑n+1) ∧
        (R δ < (c/2)*δ ∨ (2*c)*δ < R δ) := by
      have hε : 0<(1:ℝ)/(↑n+1) := by positivity
      obtain ⟨δ,hd,hε',hb⟩ := H _ hε
      refine ⟨δ,hd,hε',?_⟩
      by_cases h : (c/2)*δ≤R δ
      · exact Or.inr (hb h)
      · exact Or.inl (lt_of_not_ge h)
    choose δ hd hε hfail using someFail
    have hδ : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero (fun n => (hd n).le) (fun n => (hε n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hg := hlim δ hδ (Eventually.of_forall hd)
    have hLo := (tendsto_order.mp hg).1 (c/2) (by linarith)
    have hHi := (tendsto_order.mp hg).2 (2*c) (by linarith)
    have contra : ∀ᶠ _ in (atTop : Filter ℕ), False := by
      filter_upwards [hLo,hHi] with n hl hh
      have hL := (lt_div_iff₀ (hd n)).1 hl
      have hH := (div_lt_iff₀ (hd n)).1 hh
      exact (hfail n).elim (not_lt_of_ge hL.le) (not_lt_of_ge hH.le)
    obtain ⟨n,hN⟩ := eventually_atTop.1 contra
    exact hN n le_rfl
  obtain ⟨ε,hε,H⟩ := uniform
  exact ⟨c/2,2*c,ε,by linarith,by linarith,hε,H⟩

/-- Original displayed rate alternatives for either graph orientation. -/
theorem trichotomy_exact_rate_alternatives (R : ℝ → ℝ)
    (h : (∀ δ≥0, R δ=1) ∨ PositiveRadiusLimit R ∨ LinearRadiusLimit R) :
    (∀ δ≥0, R δ=1) ∨ PositiveRadiusLimit R ∨ TwoSidedLinearRadius R :=
  h.imp id (Or.imp id (linear_radius_limit_bounds R))

#print axioms linear_radius_limit_bounds
#print axioms trichotomy_exact_rate_alternatives
end O34
