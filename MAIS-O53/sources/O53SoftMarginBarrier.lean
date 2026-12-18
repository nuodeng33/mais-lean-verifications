import O53RadialEnergyIdentity
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

theorem scoreProb_positive (θ : Fin m → Neuron G) (a b c : G) :
    0 < scoreProb θ a b c := by
  unfold scoreProb
  exact div_pos (Real.exp_pos _) (Finset.sum_pos' (fun d _ => (Real.exp_pos _).le)
    ⟨c,Finset.mem_univ _,Real.exp_pos _⟩)

theorem scoreProb_le_one (θ : Fin m → Neuron G) (a b c : G) :
    scoreProb θ a b c ≤ 1 := by
  have h := classWeight_wrong_sum (logit θ a b) c
  change (∑ d ∈ Finset.univ.erase c, scoreProb θ a b d) = 1 - scoreProb θ a b c at h
  linarith [Finset.sum_nonneg (s := Finset.univ.erase c)
    (f := fun d => scoreProb θ a b d) (fun d _ => (scoreProb_positive θ a b d).le)]

def tableLogLoss (θ : Fin m → Neuron G) (a b : G) : ℝ :=
  -Real.log (scoreProb θ a b (a*b))

def totalTableLogLoss (θ : Fin m → Neuron G) : ℝ := ∑ a : G, ∑ b : G, tableLogLoss θ a b

def exactSoftMargin (θ : Fin m → Neuron G) : ℝ :=
  -Real.log (Real.exp (totalTableLogLoss θ) - 1)

theorem tableLogLoss_nonneg (θ : Fin m → Neuron G) (a b : G) :
    0 ≤ tableLogLoss θ a b :=
  neg_nonneg.mpr (Real.log_nonpos (scoreProb_positive θ a b _).le (scoreProb_le_one θ a b _))

theorem totalTableLogLoss_eq (θ : Fin m → Neuron G) [Nonempty G] :
    totalTableLogLoss θ = (Fintype.card G : ℝ)^2 * loss θ := by
  unfold totalTableLogLoss tableLogLoss loss
  simp_rw [Finset.sum_neg_distrib]
  have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private theorem defect_prod_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) :
    1 - (∏ j ∈ s, p j) ≤ ∑ j ∈ s, (1 - p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have Q : 0 ≤ ∏ j ∈ s, p j := Finset.prod_nonneg (fun j _ => h0 j)
    have Q1 : ∏ j ∈ s, p j ≤ 1 := Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr (h1 i)) (sub_nonneg.mpr Q1)]

theorem exact_residual_soft_margin_factor (θ : Fin m → Neuron G) :
    1 - Real.exp (-totalTableLogLoss θ) ≤ (Fintype.card G : ℝ)^2 * fullResidual θ := by
  have local_exp (a b : G) : Real.exp (-tableLogLoss θ a b) = scoreProb θ a b (a*b) := by
    simp [tableLogLoss,Real.exp_log (scoreProb_positive θ a b _)]
  have e : Real.exp (-totalTableLogLoss θ) =
      ∏ a : G, ∏ b : G, scoreProb θ a b (a*b) := by
    unfold totalTableLogLoss
    simp_rw [← Finset.sum_neg_distrib, Real.exp_sum,local_exp]
  rw [e]
  have prod0 (a : G) : 0 ≤ ∏ b : G, scoreProb θ a b (a*b) :=
    Finset.prod_nonneg (fun b _ => (scoreProb_positive θ a b _).le)
  have prod1 (a : G) : ∏ b : G, scoreProb θ a b (a*b) ≤ 1 :=
    Finset.prod_le_one₀ (fun b _ => (scoreProb_positive θ a b _).le) (fun b _ => scoreProb_le_one θ a b _)
  refine (defect_prod_le_sum Finset.univ _ prod0 prod1).trans ?_
  have H := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    defect_prod_le_sum Finset.univ (fun b => scoreProb θ a b (a*b))
      (fun b => (scoreProb_positive θ a b _).le) (fun b => scoreProb_le_one θ a b _))
  by_cases h : (Fintype.card G : ℝ) = 0
  · have h' : Fintype.card G = 0 := by exact_mod_cast h
    have I : IsEmpty G := Fintype.card_eq_zero_iff.mp h'
    simp [h]
  · unfold fullResidual
    rw [mul_div_cancel₀ _ (pow_ne_zero _ h)]
    exact H

theorem exact_soft_margin_le_each (θ : Fin m → Neuron G) (a b c : G) (hc : c ≠ a*b) :
    exactSoftMargin θ ≤ logit θ a b (a*b) - logit θ a b c := by
  let p := scoreProb θ a b (a*b)
  let q := scoreProb θ a b c
  have hp : 0 < p := scoreProb_positive θ a b _
  have hq : 0 < q := scoreProb_positive θ a b c
  have denom : 0 < ∑ d, Real.exp (logit θ a b d) :=
    Finset.sum_pos' (fun d _ => (Real.exp_pos _).le) ⟨c,Finset.mem_univ _,Real.exp_pos _⟩
  have S := classWeight_wrong_sum (logit θ a b) (a*b)
  change (∑ d ∈ Finset.univ.erase (a*b), scoreProb θ a b d) = 1-p at S
  have qb : q ≤ 1-p := by
    rw [← S]
    exact Finset.single_le_sum (fun d _ => (scoreProb_positive θ a b d).le)
      (Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩)
  have ratio : Real.exp (logit θ a b c - logit θ a b (a*b)) = q/p := by
    rw [Real.exp_sub]
    dsimp [p,q,scoreProb]
    field_simp [denom.ne',(Real.exp_pos _).ne']
  have el : Real.exp (tableLogLoss θ a b) = p⁻¹ := by
    rw [tableLogLoss,Real.exp_neg,Real.exp_log hp]
  have weak : tableLogLoss θ a b ≤ totalTableLogLoss θ := by
    apply (Finset.single_le_sum (s := Finset.univ) (f := tableLogLoss θ a)
      (fun j _ => tableLogLoss_nonneg θ a j) (Finset.mem_univ b)).trans
    exact Finset.single_le_sum (fun i _ =>
      Finset.sum_nonneg (fun j _ => tableLogLoss_nonneg θ i j)) (Finset.mem_univ a)
  have eweak := Real.exp_le_exp.mpr weak
  rw [el] at eweak
  have bound : Real.exp (logit θ a b c - logit θ a b (a*b)) ≤ Real.exp (totalTableLogLoss θ) - 1 := by
    rw [ratio]
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_right eweak hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hh
    nlinarith only [qb,hh]
  have pos := (Real.exp_pos _).trans_le bound
  have result := Real.log_le_log (Real.exp_pos _) bound
  rw [Real.log_exp] at result
  unfold exactSoftMargin
  linarith

#print axioms exact_residual_soft_margin_factor
#print axioms exact_soft_margin_le_each
end
end MAIS.O53
