import O53GaussianFiniteTrainingBudget
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace MAIS.O53
open Set
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}

theorem original_correct_probability_lt_one (θ : Fin m → Neuron G)
    (hG : 1 < Fintype.card G) (a b : G) :
    scoreProb θ a b (a*b) < 1 := by
  have ne : (Finset.univ.erase (a*b)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ (a*b)),Finset.card_univ]
    omega
  have P : 0 < ∑ c ∈ Finset.univ.erase (a*b), scoreProb θ a b c := by
    obtain ⟨c,hc⟩ := ne
    exact Finset.sum_pos' (fun d _ => (scoreProb_positive θ a b d).le)
      ⟨c,hc,scoreProb_positive θ a b c⟩
  have W := classWeight_wrong_sum (logit θ a b) (a*b)
  change (∑ c ∈ Finset.univ.erase (a*b), scoreProb θ a b c) = 1-scoreProb θ a b (a*b) at W
  rw [W] at P
  linarith

theorem original_loss_and_residual_positive (θ : Fin m → Neuron G)
    (hG : 1 < Fintype.card G) : 0 < loss θ ∧ 0 < fullResidual θ := by
  have n : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have L (a b : G) : 0 < tableLogLoss θ a b :=
    neg_pos.mpr (Real.log_neg (scoreProb_positive θ a b _) (original_correct_probability_lt_one θ hG a b))
  have R (a b : G) : 0 < 1-scoreProb θ a b (a*b) :=
    sub_pos.mpr (original_correct_probability_lt_one θ hG a b)
  have Lt : 0 < totalTableLogLoss θ := by
    unfold totalTableLogLoss
    exact Finset.sum_pos (fun a _ => Finset.sum_pos (fun b _ => L a b) Finset.univ_nonempty)
      Finset.univ_nonempty
  rw [totalTableLogLoss_eq] at Lt
  exact ⟨pos_of_mul_pos_right Lt (sq_nonneg _), div_pos
    (Finset.sum_pos (fun a _ => Finset.sum_pos (fun b _ => R a b) Finset.univ_nonempty)
      Finset.univ_nonempty) (sq_pos_of_pos n)⟩

/-- Uniform upper radial energy derivative, without the trajectory's eventual
residual budget or a bound on the initial state. -/
theorem original_margin_mass_global_upper (θ : Fin m → Neuron G)
    (hG : 1 < Fintype.card G) :
    exactSignedMarginMass θ ≤ ((Fintype.card G - 1 : ℕ) : ℝ) := by
  have p := (original_loss_and_residual_positive θ hG).2
  let K : ℝ := ((Fintype.card G - 1 : ℕ) : ℝ)
  have kp : 0 < K := by dsimp [K]; exact_mod_cast (show 0<Fintype.card G-1 by omega)
  have H := actual_signed_margin_mass_entropy θ hG p
  change exactSignedMarginMass θ ≤ fullResidual θ*Real.log (K/fullResidual θ) at H
  have J := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos kp p)) p.le
  have E : fullResidual θ * (K / fullResidual θ) = K := by field_simp
  rw [mul_sub,mul_one,E] at J
  change exactSignedMarginMass θ ≤ K
  linarith only [H,J,p]

theorem original_energy_global_upper_on_interval (θ : ℝ → Fin m → Neuron G)
    (a b : ℝ) (hab : a ≤ b) (hG : 1 < Fintype.card G)
    (hf : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (originalVelocity (θ t) i) t) :
    originalNormSq (θ b) ≤ originalNormSq (θ a) +
      6*((Fintype.card G-1 : ℕ):ℝ)*(b-a) := by
  let C : ℝ := 6*((Fintype.card G-1 : ℕ):ℝ)
  let g := fun t : ℝ => originalNormSq (θ t)-C*t
  have D (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt g (6*exactSignedMarginMass (θ t)-C) t := by
    have C' : HasDerivAt (fun u : ℝ => C*u) C t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul C
    exact (original_energy_along_flow θ t (hf t ht)).sub C'
  have mono : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (D t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (D t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(D t (interior_subset ht)).deriv]
      dsimp [C]
      have H := original_margin_mass_global_upper (θ t) hG
      linarith only [H]
  have h := mono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp [g,C] at h
  linarith only [h]

#print axioms original_loss_and_residual_positive
#print axioms original_energy_global_upper_on_interval
end
end MAIS.O53
