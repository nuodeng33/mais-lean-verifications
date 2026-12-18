import O53TwoClockSplit
import O53OrderUniformMarginEntry
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem order_scaled_budget_constant (B K κ τ n M C E : ℝ)
    (hB : 0 < B) (hκ : 0 < κ) (hτ : 0 < τ) (hn : 0 < n)
    (hm : M = κ*n*τ^3/2) (hc : C ≤ M) (he : E ≤ K*n*τ^2) :
    B/τ + (E+6*(M+C)*(B/τ))/(3*M) ≤ (5*B+2*K/(3*κ))/τ := by
  have Mp : 0 < M := by rw [hm]; positivity
  have add : E+6*(M+C)*(B/τ) ≤ K*n*τ^2+12*M*(B/τ) := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hc (show 0 ≤ 6*(B/τ) by positivity)]
  refine add_le_add_right (div_le_div_of_nonneg_right add (show 0 ≤ 3*M by positivity)) _ |>.trans ?_
  rw [hm]
  field_simp [hτ.ne',hκ.ne',hn.ne']; ring_nf; norm_num

/-- Conditional only on the two quantitative birth bounds and regularity
of the physical solution. No initial motion or total residual assumption. -/
def orderAnchorKappa (n : ℕ) : ℝ :=
  3*orderAnchorAlpha n*orderAnchorClock n/(2*(n:ℝ)^5)

theorem original_gaussian_conditional_residual_budget_by_order (K : ℝ) :
    let B := orderAnchorClock (Fintype.card G)
    let κ := orderAnchorKappa (Fintype.card G)
      ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m → 1 < Fintype.card G →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
          Bad ≤ ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) ∧
        ∀ x ∉ Bad, ∀ (θ : ℝ → Fin m → Neuron G) (T : ℝ), 0 ≤ T →
          (∀ i, packedNeuron (θ 0) i = embedRawTriple (x i)) →
          (∀ i t, t ∈ Icc 0 T → HasDerivAt
            (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) →
          (∀ i, ContinuousOn (fun t => originalVelocity (θ t) i) (Icc 0 T)) →
          ContinuousOn (fun t => fullResidual (θ t)) (Icc 0 T) →
          ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc 0 T) →
          (∀ t ∈ Icc 0 T, 0 < loss (θ t)) →
          (∀ t ∈ Icc 0 T, 0 < originalRadius (θ t)) →
          let M := κ*(m:ℝ)*τ^3/2
          Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
          -M ≤ exactSoftMargin (θ 0) →
          originalNormSq (θ 0) ≤ K*(m:ℝ)*τ^2 →
          (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*K/(3*κ))/τ := by
  intro B κ
  obtain ⟨p,hp,H⟩ := original_gaussian_margin_entry_by_order (G := G)
  have hB : 0 < B := orderAnchorClock_pos _
  have hα := orderAnchorAlpha_pos (Fintype.card G)
  have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have kpos : 0 < κ := by dsimp only [κ,orderAnchorKappa]; positivity
  refine ⟨p,hp,?_⟩
  intro τ m hτ hm hg
  obtain ⟨Bad,hB',good⟩ := H τ m hτ hm
  refine ⟨Bad,hB',?_⟩
  intro x hx θ T hT init flow vel Pp Ap lp rp M big g0 E
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have Mp : 0 < M := by dsimp [M]; positivity
  have mono := original_residual_clock_monotone θ T Pp
  have gain (t : ℝ) (ht : t ∈ Icc 0 T)
      (clk : (∫ v in 0..t, fullResidual (θ v)) = B/τ) :
      M ≤ exactSoftMargin (θ t) := by
    have sub : Icc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
    have hq s (hs : s ∈ Icc 0 t) : (∫ v in 0..s, fullResidual (θ v)) ≤ B/τ := by
      rw [← clk]
      exact mono (sub hs) ht hs.2
    have g := good x hx θ t ht.1 init (fun i s hs => flow i s (sub hs))
      (fun i => (vel i).mono sub) (Pp.mono sub) hq (fun s hs => lp s (sub hs)) clk
    change exactSoftMargin (θ 0) + κ*((m:ℝ)*τ^3) ≤ exactSoftMargin (θ t) at g
    dsimp only [M] at g0 ⊢
    nlinarith only [g,g0]
  exact (original_finite_residual_budget_of_cutoff_gain θ T (B/τ) M hT (by positivity) Mp hg
    (fun t ht i => flow i t ht) rp lp Ap Pp gain).trans
    (order_scaled_budget_constant B K κ τ (m:ℝ) M _ _ hB kpos hτ hmp rfl big E)

#print axioms original_gaussian_conditional_residual_budget_by_order
end
end MAIS.O53
