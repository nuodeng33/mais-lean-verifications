import O53GaussianMarginEntry
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}

private theorem entropy_tangent (q u : ℝ) (hq : 0 < q) (hu : 0 < u) :
    q * (-Real.log q) ≤ q * (-Real.log u) + (u-q) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hq)) hq.le
  rw [Real.log_div hu.ne' hq.ne'] at h
  simp only [mul_sub,mul_div_cancel₀ _ hq.ne',mul_one] at h
  linarith

omit [DecidableEq G] in
private theorem actual_margin_log_probability (θ : Fin m → Neuron G) (a b c : G) :
    logit θ a b (a*b) - logit θ a b c =
      Real.log (scoreProb θ a b (a*b)) - Real.log (scoreProb θ a b c) := by
  let Z : ℝ := ∑ d, Real.exp (logit θ a b d)
  have Zp : 0 < Z := Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le)
    ⟨c, Finset.mem_univ _, Real.exp_pos _⟩
  change _ = Real.log (Real.exp _ / Z) - Real.log (Real.exp _ / Z)
  rw [Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_div (Real.exp_pos _).ne' Zp.ne']
  simp only [Real.log_exp]
  ring

/-- Upper entropy bound on the physical radial-energy integrand from exact
wrong-class softmax probabilities. Uses neither a surrogate loss nor an
initialization assumption. -/
theorem actual_signed_margin_mass_entropy (θ : Fin m → Neuron G)
    (hG : 1 < Fintype.card G) (hP : 0 < fullResidual θ) :
    exactSignedMarginMass θ ≤
      fullResidual θ * Real.log (((Fintype.card G - 1 : ℕ) : ℝ) / fullResidual θ) := by
  let P := fullResidual θ
  let N : ℝ := (Fintype.card G : ℝ)^2
  let K : ℝ := ((Fintype.card G - 1 : ℕ) : ℝ)
  let u : ℝ := P/K
  let q := scoreProb θ
  have Np : 0 < N := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_pos c _
  have Kp : 0 < K := by
    dsimp [K]
    exact_mod_cast (show 0 < Fintype.card G - 1 by omega)
  have up : 0 < u := div_pos hP Kp
  have pSum : (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), q a b c) = N*P := by
    have z := fullResidual_wrong_sum θ
    dsimp only [P,N,q]
    rw [← z]
    field_simp [show (Fintype.card G : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]
  have uSum : (∑ a : G, ∑ b : G, ∑ _c ∈ Finset.univ.erase (a*b), u) = N*P := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,nsmul_eq_mul]
    dsimp only [N,u,K]
    have X : (((Fintype.card G - 1 : ℕ) : ℝ) * (P / ((Fintype.card G - 1 : ℕ) : ℝ))) = P := by
      rw [mul_comm,div_mul_cancel₀ _ (show ((Fintype.card G - 1 : ℕ) : ℝ) ≠ 0 from Kp.ne')]
    rw [X]
    ring
  have pt (a b c : G) :
      q a b c * (logit θ a b (a*b) - logit θ a b c) ≤
        q a b c * (-Real.log u) + (u-q a b c) := by
    have Q : 0 < q a b c := scoreProb_positive θ a b c
    have L := Real.log_nonpos (scoreProb_positive θ a b (a*b)).le (scoreProb_le_one θ a b (a*b))
    rw [actual_margin_log_probability]
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.log (scoreProb θ a b (a*b)) -
      Real.log (scoreProb θ a b c) ≤ -Real.log (q a b c)) Q.le).trans (entropy_tangent _ _ Q up)
  have sm := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      Finset.sum_le_sum (s := Finset.univ.erase (a*b)) (fun c _ => pt a b c)))
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul] at sm
  rw [pSum,uSum,sub_self,add_zero] at sm
  unfold exactSignedMarginMass
  apply (div_le_iff₀ Np).mpr
  change _ ≤ P * Real.log (K/P) * N
  have eq : -Real.log u = Real.log (K/P) := by
    dsimp only [u]
    rw [Real.log_div hP.ne' Kp.ne', Real.log_div Kp.ne' hP.ne']
    ring
  rw [eq] at sm
  convert sm using 1; ring

theorem actual_signed_margin_mass_before_entry (θ : Fin m → Neuron G) (M : ℝ)
    (hG : 1 < Fintype.card G) (hM : 0 ≤ M) (hl : 0 < totalTableLogLoss θ)
    (hg : exactSoftMargin θ ≤ M) :
    exactSignedMarginMass θ ≤ fullResidual θ *
      (M + Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))) := by
  let N : ℝ := (Fintype.card G : ℝ)^2
  let K : ℝ := ((Fintype.card G-1 : ℕ) : ℝ)
  let E := Real.exp (totalTableLogLoss θ)
  let P := fullResidual θ
  have Np : 0 < N := by
    have c : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_pos c _
  have Kp : 0 < K := by
    dsimp [K]
    exact_mod_cast (show 0 < Fintype.card G - 1 by omega)
  have he : 1 < E := Real.one_lt_exp_iff.mpr hl
  have f : 1-E⁻¹ ≤ N*P := by
    simpa only [Real.exp_neg] using exact_residual_soft_margin_factor θ
  have e : (E-1)⁻¹ ≤ Real.exp M := by
    have z := Real.exp_le_exp.mpr hg
    simpa only [exactSoftMargin,Real.exp_neg,Real.exp_log (sub_pos.mpr he),E] using z
  have eq : (1-E⁻¹)*(1+(E-1)⁻¹) = 1 := by
    field_simp [show E ≠ 0 by linarith, (sub_pos.mpr he).ne']
    ring
  have pp : 0 < 1-E⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ he)
  have M' : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr hM
  have F := (mul_le_mul_of_nonneg_left (by linarith only [e,M'] :
      1+(E-1)⁻¹ ≤ 2*Real.exp M) pp.le).trans
    (mul_le_mul_of_nonneg_right f (show 0 ≤ 2*Real.exp M by positivity))
  rw [eq] at F
  have hp : 0 < P := by
    by_contra! neg
    have z := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Np.le neg)
      (show 0 ≤ 2*Real.exp M by positivity)
    linarith
  have hratio : K/P ≤ (2*N*K)*Real.exp M := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left F Kp.le]
  have logb := Real.log_le_log (div_pos Kp hp) hratio
  rw [Real.log_mul (by positivity : 2*N*K ≠ 0) (Real.exp_pos _).ne',Real.log_exp] at logb
  exact (actual_signed_margin_mass_entropy θ hG hp).trans
    (mul_le_mul_of_nonneg_left (by simpa [N,K,add_comm] using logb) hp.le)

open Set MeasureTheory in
theorem original_energy_bound_before_entry
    (θ : ℝ → Fin m → Neuron G) (a b M : ℝ) (hab : a ≤ b)
    (hG : 1 < Fintype.card G) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i)
      (originalVelocity (θ t) i) t)
    (lp : ∀ t ∈ Icc a b, 0 < totalTableLogLoss (θ t))
    (cap : ∀ t ∈ Icc a b, exactSoftMargin (θ t) ≤ M)
    (Ap : ContinuousOn (fun t => exactSignedMarginMass (θ t)) (Icc a b))
    (Pp : ContinuousOn (fun t => fullResidual (θ t)) (Icc a b)) :
    originalNormSq (θ b) ≤ originalNormSq (θ a) +
      6*(M + Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))) *
        (∫ t in a..b, fullResidual (θ t)) := by
  let C : ℝ := M + Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ))
  have Aint := (Ap.intervalIntegrable_of_Icc (μ := volume) hab).const_mul 6
  have h : (∫ t in a..b, 6*exactSignedMarginMass (θ t)) =
      originalNormSq (θ b) - originalNormSq (θ a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => originalNormSq (θ t)) _ Aint
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact original_energy_along_flow θ t (hf t ht)
  have cmp (t : ℝ) (ht : t ∈ Icc a b) :
      6*exactSignedMarginMass (θ t) ≤ (6*C)*fullResidual (θ t) := by
    have p := actual_signed_margin_mass_before_entry (θ t) M hG hM (lp t ht) (cap t ht)
    change exactSignedMarginMass (θ t) ≤ fullResidual (θ t)*C at p
    nlinarith only [p]
  have V := intervalIntegral.integral_mono_on hab Aint
    ((Pp.intervalIntegrable_of_Icc (μ := volume) hab).const_mul (6*C)) cmp
  rw [h,intervalIntegral.integral_const_mul] at V
  linarith only [V]

#print axioms original_energy_bound_before_entry
#print axioms actual_signed_margin_mass_before_entry
#print axioms actual_signed_margin_mass_entropy
end
end MAIS.O53
