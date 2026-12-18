import O53GaussianBirthLogitProbability
namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}

omit [DecidableEq G] in
theorem original_total_loss_le_of_logit_cap (θ : Fin m → Neuron G) (a : ℝ)
    (ha : ∀ x y z, |logit θ x y z| ≤ a) :
    totalTableLogLoss θ ≤ (Fintype.card G : ℝ)^2*(Real.log (Fintype.card G : ℝ)+2*a) := by
  have npos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have H (x y : G) : tableLogLoss θ x y ≤ Real.log (Fintype.card G : ℝ)+2*a := by
    let Z := ∑ z, Real.exp (logit θ x y z)
    have zp : 0 < Z := Finset.sum_pos' (fun z _ => (Real.exp_pos _).le)
      ⟨x,Finset.mem_univ _,Real.exp_pos _⟩
    have zb : Z ≤ (Fintype.card G : ℝ)*Real.exp a := by
      calc
        Z ≤ ∑ z : G, Real.exp a :=
          Finset.sum_le_sum (fun z _ => Real.exp_le_exp.mpr (le_abs_self _ |>.trans (ha x y z)))
        _ = _ := by simp [nsmul_eq_mul]
    have logZ := Real.log_le_log zp zb
    rw [Real.log_mul npos.ne' (Real.exp_pos _).ne',Real.log_exp] at logZ
    have lc := (abs_le.mp (ha x y (x*y))).1
    change -Real.log (Real.exp (logit θ x y (x*y))/Z) ≤ _
    rw [Real.log_div (Real.exp_pos _).ne' zp.ne',Real.log_exp]
    linarith
  calc
    _ ≤ ∑ _ : G, ∑ _ : G, (Real.log (Fintype.card G : ℝ)+2*a) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => H x y
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]; ring

theorem original_soft_margin_ge_neg_total_loss (θ : Fin m → Neuron G) :
    -totalTableLogLoss θ ≤ exactSoftMargin θ := by
  let T := totalTableLogLoss θ
  have t0 : 0 ≤ T := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    tableLogLoss_nonneg θ x y
  change -T ≤ -Real.log (Real.exp T-1)
  by_cases eq : T=0
  · simp [eq]
  have ep : 0 < Real.exp T-1 := by
    have p : 0 < T := lt_of_le_of_ne t0 (Ne.symm eq)
    linarith only [Real.one_lt_exp_iff.mpr p]
  have h := Real.log_le_log ep (show Real.exp T-1 ≤ Real.exp T by linarith)
  rw [Real.log_exp] at h
  linarith

theorem original_born_margin_bad_probability
    (τ ε M : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (m : ℕ) (hm : 0 < m)
    (bound : (Fintype.card G : ℝ)^2*
      (Real.log (Fintype.card G : ℝ)+2*(ε*(m:ℝ)*τ^3)) ≤ M) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    μ {p | exactSoftMargin (fun i => ⟨(p i).1,(p i).2.1,(p i).2.2⟩) < -M} ≤
      ∑ z : G × G × G, ENNReal.ofReal
        (Var[gaussianNeuronCoordinate z.1 z.2.1 z.2.2; originalIndependentGaussianTriple 1] /
          ((m:ℝ)*ε^2)) := by
  intro μ
  refine (measure_mono ?_).trans (gaussian_table_bad_probability (G:=G) τ ε hτ hε m hm)
  intro p hp
  let θ : Fin m → Neuron G := fun i => ⟨(p i).1,(p i).2.1,(p i).2.2⟩
  change exactSoftMargin θ < -M at hp
  change ∃ a b c : G, ε*(m:ℝ)*τ^3 < |logit θ a b c|
  by_contra hh
  push Not at hh
  have H := original_total_loss_le_of_logit_cap θ _ hh
  have S := original_soft_margin_ge_neg_total_loss θ
  linarith

theorem original_born_margin_bad_at_entry_scale
    (τ κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) (m : ℕ) (hm : 0 < m)
    (hsize : 2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ κ*(m:ℝ)*τ^3/2) :
    let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
    μ {p | exactSoftMargin (fun i => ⟨(p i).1,(p i).2.1,(p i).2.2⟩) < -(κ*(m:ℝ)*τ^3/2)} ≤
      ∑ z : G × G × G, ENNReal.ofReal
        (Var[gaussianNeuronCoordinate z.1 z.2.1 z.2.2; originalIndependentGaussianTriple 1] /
          ((m:ℝ)*(κ/(8*(Fintype.card G : ℝ)^2))^2)) := by
  have npos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card G : ℝ)^2*
      (Real.log (Fintype.card G : ℝ)+2*(κ/(8*(Fintype.card G : ℝ)^2)*(m:ℝ)*τ^3)) ≤
      κ*(m:ℝ)*τ^3/2 := by
    have E : (Fintype.card G : ℝ)^2*
        (2*(κ/(8*(Fintype.card G : ℝ)^2)*(m:ℝ)*τ^3)) = κ*(m:ℝ)*τ^3/4 := by
      field_simp
      ring
    rw [mul_add,E]
    linarith only [hsize]
  exact original_born_margin_bad_probability τ _ _ hτ (by positivity) m hm h

#print axioms original_born_margin_bad_at_entry_scale
#print axioms original_total_loss_le_of_logit_cap
#print axioms original_soft_margin_ge_neg_total_loss
#print axioms original_born_margin_bad_probability
end
end MAIS.O53
