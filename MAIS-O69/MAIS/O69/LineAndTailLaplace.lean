import MAIS.O69.ModelAndBounds
import MAIS.O69.LaplaceIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# MAIS-O69 (`MAIS-A6 Problem 6.1`): Concrete Empirical Estimator, Line Chart, & Complement Bounds

## Contents
1. Concrete empirical localized posterior partition function `Z_emp`, numerator `N_emp`,
   and estimator `estEmp t γ ybar = N_emp t γ ybar Theta / Z_emp t γ ybar Theta` on the compact
   2D parameter ball `Theta = {w ∈ ℝ² : w₁² + w₂² ≤ 9}`, proved equal to the exact empirical
   loss posterior expectation via `empiricalLoss_sub_wStar`.
2. Concrete measurable disjoint partition `Theta = U_L ∪ U_O ∪ Tail1 ∪ Tail2`.
3. **2D Line-Chart Laplace Approximation** (valid uniformly for ALL `t_n → ∞`, `γ_n → ∞`,
   `√t_n * ybar_n → 0` without regime restrictions):
   - `lineChart_Z_asymp`: `√((t_n + γ_n) * γ_n) * Z_emp (t_n) (γ_n) (ybar_n) U_L → 2π`.
   - `lineChart_N_asymp`: `√((t_n + γ_n) * γ_n) * N_emp (t_n) (γ_n) (ybar_n) U_L - (t_n / (t_n + γ_n)) * π → 0`.
4. **Uniform Complement Negligibility** (valid for ALL `t_n → ∞`, `γ_n → ∞`, `√t_n * ybar_n → 0`):
   - `tail1_Z_negligible`, `tail1_N_negligible`, `tail2_Z_negligible`, `tail2_N_negligible`.
-/

namespace MAIS.O69

open Real MeasureTheory Set Filter Topology

noncomputable section

/-! ### 1. Concrete Empirical Potential, Partition Function, Numerator, & Estimator -/

/-- Shifted empirical localized potential
    `V_n^{emp}(w) = t * (K(w) - ȳ μ(w)) + (γ / 2) * ‖w - w*‖²`.
    By `empiricalLoss_sub_wStar`, for `ȳ = sampleMean Y` this equals
    `t * (L_n(w) - L_n(w*)) + (γ / 2) * ‖w - w*‖²`. -/
def empV (t γ ybar : ℝ) (w : ℝ × ℝ) : ℝ :=
  t * (K w - ybar * mu w) + (γ / 2) * distSqToStar w

/-- Exact bridge to empirical loss: `empV t γ (sampleMean Y) w = t (L_n(w) - L_n(w*)) + (γ/2) ‖w - w*‖²`. -/
theorem empV_eq_empiricalLoss {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) (t γ : ℝ) (w : ℝ × ℝ) :
    empV t γ (sampleMean Y) w =
      t * (empiricalLoss Y w - empiricalLoss Y wStar) + (γ / 2) * distSqToStar w := by
  unfold empV
  rw [empiricalLoss_sub_wStar hn Y w]

/-- Empirical partition function on a measurable region `A ⊆ ℝ²`. -/
def Z_emp (t γ ybar : ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ w in A, exp (-empV t γ ybar w)

/-- Empirical numerator `∫_A t (K(w) - ȳ μ(w)) exp(-V_n^{emp}(w)) dw`. -/
def N_emp (t γ ybar : ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ w in A, t * (K w - ybar * mu w) * exp (-empV t γ ybar w)

/-- Concrete localized posterior LLC estimator `λ̂_n(w*; γ)` on the compact parameter ball `Theta`. -/
def estEmp (t γ ybar : ℝ) : ℝ :=
  N_emp t γ ybar Theta / Z_emp t γ ybar Theta

/-! ### 2. Concrete Disjoint Chart Partition `Theta = U_L ∪ U_O ∪ Tail1 ∪ Tail2` -/

/-- Regular line chart `U_L = [7/8, 9/8] × [-1/8, 1/8]` centered at `w* = (1, 0)`. -/
def U_L : Set (ℝ × ℝ) :=
  Icc (7 / 8 : ℝ) (9 / 8) ×ˢ Icc (-1 / 8 : ℝ) (1 / 8)

/-- Isolated-origin chart `U_O = {w ∈ ℝ² : w₁² + w₂² ≤ 1/4}`. -/
def U_O : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4}

/-- Complement piece 1: near the line `w₁ = 1` but away from `w₂ = 0`. -/
def Tail1 : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | w ∈ Theta ∧ |w.1 - 1| ≤ 1 / 8 ∧ 1 / 8 < |w.2|}

/-- Complement piece 2: away from both `w₁ = 1` and the origin ball `U_O`. -/
def Tail2 : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | w ∈ Theta ∧ 1 / 8 < |w.1 - 1| ∧ 1 / 4 < w.1 ^ 2 + w.2 ^ 2}

lemma Theta_subset_box : Theta ⊆ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  intro w hw
  change w.1 ^ 2 + w.2 ^ 2 ≤ 9 at hw
  have h1 : w.1 ^ 2 ≤ 9 := by linarith [sq_nonneg w.2]
  have h2 : w.2 ^ 2 ≤ 9 := by linarith [sq_nonneg w.1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma U_L_subset_Theta : U_L ⊆ Theta := by
  intro w hw
  rcases hw with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  show w.1 ^ 2 + w.2 ^ 2 ≤ 9
  nlinarith

lemma U_O_subset_Theta : U_O ⊆ Theta := by
  intro w hw
  change w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 at hw
  show w.1 ^ 2 + w.2 ^ 2 ≤ 9
  linarith

lemma Tail1_subset_Theta : Tail1 ⊆ Theta := fun _ hw => hw.1
lemma Tail2_subset_Theta : Tail2 ⊆ Theta := fun _ hw => hw.1

lemma measurableSet_Theta : MeasurableSet Theta :=
  isClosed_le (by fun_prop) continuous_const |>.measurableSet

lemma measurableSet_U_L : MeasurableSet U_L :=
  measurableSet_Icc.prod measurableSet_Icc

lemma measurableSet_U_O : MeasurableSet U_O :=
  isClosed_le (by fun_prop) continuous_const |>.measurableSet

lemma measurableSet_Tail1 : MeasurableSet Tail1 := by
  have h1 : MeasurableSet {w : ℝ × ℝ | |w.1 - 1| ≤ (1 / 8 : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  have h2 : MeasurableSet {w : ℝ × ℝ | (1 / 8 : ℝ) < |w.2|} :=
    isOpen_lt continuous_const (by fun_prop) |>.measurableSet
  exact measurableSet_Theta.inter (h1.inter h2)

lemma measurableSet_Tail2 : MeasurableSet Tail2 := by
  have h1 : MeasurableSet {w : ℝ × ℝ | (1 / 8 : ℝ) < |w.1 - 1|} :=
    isOpen_lt continuous_const (by fun_prop) |>.measurableSet
  have h2 : MeasurableSet {w : ℝ × ℝ | (1 / 4 : ℝ) < w.1 ^ 2 + w.2 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop) |>.measurableSet
  exact measurableSet_Theta.inter (h1.inter h2)

lemma disjoint_U_L_U_O : Disjoint U_L U_O := by
  rw [Set.disjoint_left]
  intro w hL hO
  rcases hL with ⟨⟨h1l, _⟩, _⟩
  change w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 at hO
  nlinarith [sq_nonneg w.2]

lemma disjoint_U_L_Tail1 : Disjoint U_L Tail1 := by
  rw [Set.disjoint_left]
  intro w hL hT
  rcases hL with ⟨_, ⟨h2l, h2u⟩⟩
  have : |w.2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hT.2.2]

lemma disjoint_U_L_Tail2 : Disjoint U_L Tail2 := by
  rw [Set.disjoint_left]
  intro w hL hT
  rcases hL with ⟨⟨h1l, h1u⟩, _⟩
  have : |w.1 - 1| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hT.2.1]

lemma disjoint_U_O_Tail1 : Disjoint U_O Tail1 := by
  rw [Set.disjoint_left]
  intro w hO hT
  have h1 := (abs_le.mp hT.2.1).1
  change w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 at hO
  nlinarith [sq_nonneg w.2]

lemma disjoint_U_O_Tail2 : Disjoint U_O Tail2 := by
  rw [Set.disjoint_left]
  intro w hO hT
  change w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4 at hO
  linarith [hO, hT.2.2]

lemma disjoint_Tail1_Tail2 : Disjoint Tail1 Tail2 := by
  rw [Set.disjoint_left]
  intro w h1 h2
  linarith [h1.2.1, h2.2.1]

lemma Theta_eq_union : Theta = U_L ∪ U_O ∪ Tail1 ∪ Tail2 := by
  ext w
  constructor
  · intro hw
    by_cases h1 : |w.1 - 1| ≤ 1 / 8
    · by_cases h2 : |w.2| ≤ 1 / 8
      · left; left; left
        have h1' := abs_le.mp h1
        have h2' := abs_le.mp h2
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · left; right
        exact ⟨hw, h1, lt_of_not_ge h2⟩
    · by_cases hO : w.1 ^ 2 + w.2 ^ 2 ≤ 1 / 4
      · left; left; right; exact hO
      · right; exact ⟨hw, lt_of_not_ge h1, lt_of_not_ge hO⟩
  · rintro (((hL | hO) | hT1) | hT2)
    · exact U_L_subset_Theta hL
    · exact U_O_subset_Theta hO
    · exact Tail1_subset_Theta hT1
    · exact Tail2_subset_Theta hT2

lemma isCompact_Theta : IsCompact Theta := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc)
    (isClosed_le (by fun_prop) continuous_const)
    Theta_subset_box

lemma continuous_mu : Continuous mu := by unfold mu; fun_prop
lemma continuous_K : Continuous K := by unfold K; exact (continuous_mu.pow 2).div_const 2
lemma continuous_distSqToStar : Continuous distSqToStar := by unfold distSqToStar; fun_prop
lemma continuous_empV (t γ ybar : ℝ) : Continuous (empV t γ ybar) := by
  unfold empV
  exact (continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).add
    (continuous_const.mul continuous_distSqToStar)

lemma integrableOn_Z_emp (t γ ybar : ℝ) {A : Set (ℝ × ℝ)} (hA : A ⊆ Theta) :
    IntegrableOn (fun w => exp (-empV t γ ybar w)) A :=
  ((Real.continuous_exp.comp (continuous_empV t γ ybar).neg).continuousOn.integrableOn_compact
    isCompact_Theta).mono_set hA

lemma integrableOn_N_emp (t γ ybar : ℝ) {A : Set (ℝ × ℝ)} (hA : A ⊆ Theta) :
    IntegrableOn (fun w => t * (K w - ybar * mu w) * exp (-empV t γ ybar w)) A := by
  have hcont : Continuous (fun w => t * (K w - ybar * mu w) * exp (-empV t γ ybar w)) :=
    (continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
      (Real.continuous_exp.comp (continuous_empV t γ ybar).neg)
  exact (hcont.continuousOn.integrableOn_compact isCompact_Theta).mono_set hA

lemma Z_emp_Theta_eq_sum (t γ ybar : ℝ) :
    Z_emp t γ ybar Theta =
      Z_emp t γ ybar U_L + Z_emp t γ ybar U_O + Z_emp t γ ybar Tail1 + Z_emp t γ ybar Tail2 := by
  unfold Z_emp
  rw [Theta_eq_union]
  have h1 : Disjoint (U_L ∪ U_O ∪ Tail1) Tail2 :=
    (disjoint_U_L_Tail2.union_left disjoint_U_O_Tail2).union_left disjoint_Tail1_Tail2
  have h2 : Disjoint (U_L ∪ U_O) Tail1 :=
    disjoint_U_L_Tail1.union_left disjoint_U_O_Tail1
  rw [setIntegral_union h1 measurableSet_Tail2
      (integrableOn_Z_emp t γ ybar (Set.union_subset (Set.union_subset U_L_subset_Theta U_O_subset_Theta) Tail1_subset_Theta))
      (integrableOn_Z_emp t γ ybar Tail2_subset_Theta)]
  rw [setIntegral_union h2 measurableSet_Tail1
      (integrableOn_Z_emp t γ ybar (Set.union_subset U_L_subset_Theta U_O_subset_Theta))
      (integrableOn_Z_emp t γ ybar Tail1_subset_Theta)]
  rw [setIntegral_union disjoint_U_L_U_O measurableSet_U_O
      (integrableOn_Z_emp t γ ybar U_L_subset_Theta)
      (integrableOn_Z_emp t γ ybar U_O_subset_Theta)]

lemma N_emp_Theta_eq_sum (t γ ybar : ℝ) :
    N_emp t γ ybar Theta =
      N_emp t γ ybar U_L + N_emp t γ ybar U_O + N_emp t γ ybar Tail1 + N_emp t γ ybar Tail2 := by
  unfold N_emp
  rw [Theta_eq_union]
  have h1 : Disjoint (U_L ∪ U_O ∪ Tail1) Tail2 :=
    (disjoint_U_L_Tail2.union_left disjoint_U_O_Tail2).union_left disjoint_Tail1_Tail2
  have h2 : Disjoint (U_L ∪ U_O) Tail1 :=
    disjoint_U_L_Tail1.union_left disjoint_U_O_Tail1
  rw [setIntegral_union h1 measurableSet_Tail2
      (integrableOn_N_emp t γ ybar (Set.union_subset (Set.union_subset U_L_subset_Theta U_O_subset_Theta) Tail1_subset_Theta))
      (integrableOn_N_emp t γ ybar Tail2_subset_Theta)]
  rw [setIntegral_union h2 measurableSet_Tail1
      (integrableOn_N_emp t γ ybar (Set.union_subset U_L_subset_Theta U_O_subset_Theta))
      (integrableOn_N_emp t γ ybar Tail1_subset_Theta)]
  rw [setIntegral_union disjoint_U_L_U_O measurableSet_U_O
      (integrableOn_N_emp t γ ybar U_L_subset_Theta)
      (integrableOn_N_emp t γ ybar U_O_subset_Theta)]

lemma Z_emp_nonneg (t γ ybar : ℝ) (A : Set (ℝ × ℝ)) : 0 ≤ Z_emp t γ ybar A :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun _ => (exp_pos _).le)

lemma volume_Theta_le : volume Theta ≤ ENNReal.ofReal 36 := by
  have hbox : volume (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = ENNReal.ofReal 36 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (measure_mono Theta_subset_box).trans hbox.le

lemma volume_Theta_ne_top : volume Theta ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top volume_Theta_le

lemma volume_real_le_36 {A : Set (ℝ × ℝ)} (hA : A ⊆ Theta) : volume.real A ≤ 36 := by
  unfold Measure.real
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono hA).trans volume_Theta_le)

/-! ### 3. 2D Linear Change of Variables Helper -/

/-- Exact 2D affine rescaling for integrable functions on `ℝ × ℝ`:
    `∫ p, f (1 + a * p.1, b * p.2) = (a * b)⁻¹ * ∫ w, f w` for `a > 0, b > 0`. -/
lemma integral_prod_affine_of_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f) (hf' : Integrable (fun p : ℝ × ℝ => f (1 + a * p.1, b * p.2))) :
    ∫ p : ℝ × ℝ, f (1 + a * p.1, b * p.2) = (a * b)⁻¹ * ∫ w : ℝ × ℝ, f w := by
  rw [Measure.volume_eq_prod] at hf hf' ⊢
  rw [MeasureTheory.integral_prod _ hf', MeasureTheory.integral_prod _ hf]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, f (1 + a * x, b * y)) = b⁻¹ * ∫ y : ℝ, f (1 + a * x, y) := by
    intro x
    have h := Measure.integral_comp_mul_left (fun y => f (1 + a * x, y)) b
    rw [abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at h
    exact h
  simp_rw [hinner, integral_const_mul]
  have houter : (∫ x : ℝ, ∫ y : ℝ, f (1 + a * x, y)) = a⁻¹ * ∫ x : ℝ, ∫ y : ℝ, f (x, y) := by
    have hmul := Measure.integral_comp_mul_left (fun x => ∫ y : ℝ, f (1 + x, y)) a
    rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hmul
    rw [hmul]
    congr 1
    have hadd := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => ∫ y : ℝ, f (x, y)) (1 : ℝ)
    simpa [add_comm] using hadd
  rw [houter]
  ring

/-! ### 4. 2D Line-Chart Laplace Asymptotics (Uniform Across All Regimes) -/

/-- Rescaled line-chart radial factor `q(u, v) = ((1 + u)² + v²)²`. -/
private def qFactor (u v : ℝ) : ℝ :=
  ((1 + u) ^ 2 + v ^ 2) ^ 2

private lemma qFactor_bounds {u v : ℝ} (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ qFactor u v ∧ qFactor u v ≤ 2 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have h1 : (49 / 64 : ℝ) ≤ (1 + u) ^ 2 + v ^ 2 := by nlinarith
  have h2 : (1 + u) ^ 2 + v ^ 2 ≤ 82 / 64 := by nlinarith
  unfold qFactor
  constructor <;> nlinarith

/-- Uniform 2D Gaussian majorant on `U_L` in rescaled coordinates `(U, V)`. -/
private lemma empV_lineChart_lower {t γ ybar U V : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (hu : |U / √(t + γ)| ≤ 1 / 8) (hv : |V / √γ| ≤ 1 / 8) :
    U ^ 2 / 16 + V ^ 2 / 2 - t * ybar ^ 2 ≤ empV t γ ybar (1 + U / √(t + γ), V / √γ) := by
  set u := U / √(t + γ)
  set v := V / √γ
  have hq := (qFactor_bounds hu hv).1
  have hK : u ^ 2 / 8 ≤ K (1 + u, v) := by
    unfold K mu
    have hsimp : (1 + u - 1) = u := by ring
    rw [hsimp]
    have hq2 : (1 / 4 : ℝ) ≤ ((1 + u) ^ 2 + v ^ 2) ^ 4 := by
      unfold qFactor at hq
      nlinarith
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [show (u * ((1 + u) ^ 2 + v ^ 2) ^ 2) ^ 2 / 2 =
      u ^ 2 * ((1 + u) ^ 2 + v ^ 2) ^ 4 / 2 by ring]
  have hemp := empirical_fluctuation_lower_bound ybar (1 + u, v)
  have hdist : distSqToStar (1 + u, v) = u ^ 2 + v ^ 2 := by
    unfold distSqToStar; ring
  have hu_sq : (t + γ) * u ^ 2 = U ^ 2 := by
    dsimp [u]
    rw [div_pow, sq_sqrt (by linarith)]
    field_simp [(by linarith : t + γ ≠ 0)]
  have hv_sq : γ * v ^ 2 = V ^ 2 := by
    dsimp [v]
    rw [div_pow, sq_sqrt hγ.le]
    field_simp [hγ.ne']
  unfold empV
  rw [hdist]
  have h1 : t * ((1 / 2) * K (1 + u, v) - ybar ^ 2) ≤ t * (K (1 + u, v) - ybar * mu (1 + u, v)) :=
    mul_le_mul_of_nonneg_left hemp ht.le
  have h2 : t * (u ^ 2 / 16) ≤ t * ((1 / 2) * K (1 + u, v)) := by nlinarith
  have h3 : (t + γ) * u ^ 2 / 16 ≤ t * (u ^ 2 / 16) + (γ / 2) * u ^ 2 := by
    nlinarith [sq_nonneg u]
  linarith

/-- Helper: 2D product Gaussian `exp(-a U² - b V²)` is integrable on `ℝ × ℝ` for `a > 0, b > 0`. -/
lemma integrable_exp_neg_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) := by
  have heq : (fun p : ℝ × ℝ => exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) =
      fun p : ℝ × ℝ => exp (-a * p.1 ^ 2) * exp (-b * p.2 ^ 2) := by
    ext p; rw [← exp_add]; congr 1; ring
  rw [heq, Measure.volume_eq_prod]
  exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq hb)

/-- Helper: `p.1² * exp(-a U² - b V²)` is integrable on `ℝ × ℝ`. -/
lemma integrable_sq_mul_exp_neg_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) := by
  have heq : (fun p : ℝ × ℝ => p.1 ^ 2 * exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) =
      fun p : ℝ × ℝ => (p.1 ^ 2 * exp (-a * p.1 ^ 2)) * exp (-b * p.2 ^ 2) := by
    ext p; rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [heq, Measure.volume_eq_prod]
  have h1 : Integrable (fun x : ℝ => x ^ 2 * exp (-a * x ^ 2)) := by
    have hpos := integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
    exact hpos.congr (ae_of_all _ fun x => by simp)
  exact h1.mul_prod (integrable_exp_neg_mul_sq hb)

/-- Helper: `|p.1| * exp(-a U² - b V²)` is integrable on `ℝ × ℝ`. -/
lemma integrable_abs_mul_exp_neg_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => |p.1| * exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) := by
  have hdom : Integrable (fun p : ℝ × ℝ =>
      exp (-a * p.1 ^ 2 - b * p.2 ^ 2) + p.1 ^ 2 * exp (-a * p.1 ^ 2 - b * p.2 ^ 2)) :=
    (integrable_exp_neg_quad ha hb).add (integrable_sq_mul_exp_neg_quad ha hb)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : |p.1| ≤ 1 + p.1 ^ 2 := by
    have hsq : 0 ≤ (|p.1| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs p.1]
  have he := (exp_pos (-a * p.1 ^ 2 - b * p.2 ^ 2)).le
  nlinarith

/-- Helper: `∫ p : ℝ × ℝ, exp (-p.1² / 2 - p.2² / 2) = 2 * π`. -/
lemma integral_std_gaussian_2d :
    ∫ p : ℝ × ℝ, exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) = 2 * π := by
  have heq : (fun p : ℝ × ℝ => exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)) =
      fun p : ℝ × ℝ => exp (-(1 / 2 : ℝ) * p.1 ^ 2) * exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
    ext p; rw [← exp_add]; congr 1; ring
  rw [heq, Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => exp (-(1 / 2 : ℝ) * x ^ 2))
    (g := fun y : ℝ => exp (-(1 / 2 : ℝ) * y ^ 2))]
  have h1 : ∫ x : ℝ, exp (-(1 / 2 : ℝ) * x ^ 2) = √(2 * π) := by
    simpa using gaussian_1d_integral (a := 1) zero_lt_one
  rw [h1, mul_self_sqrt (by positivity)]

/-- Helper: `∫ p : ℝ × ℝ, (1/2) * p.1² * exp (-p.1² / 2 - p.2² / 2) = π`. -/
lemma integral_std_gaussian_2d_u2 :
    ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.1 ^ 2 * exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) = π := by
  have heq : (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1 ^ 2 * exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)) =
      fun p : ℝ × ℝ => ((1 / 2 : ℝ) * (p.1 ^ 2 * exp (-(1 / 2 : ℝ) * p.1 ^ 2))) * exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
    ext p
    have hexp : exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) =
        exp (-(1 / 2 : ℝ) * p.1 ^ 2) * exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq, Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => (1 / 2 : ℝ) * (x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2)))
    (g := fun y : ℝ => exp (-(1 / 2 : ℝ) * y ^ 2)), integral_const_mul]
  have h1 : ∫ x : ℝ, x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2) = √(2 * π) := by
    simpa using gaussian_1d_second_moment (a := 1) zero_lt_one
  have h2 : ∫ y : ℝ, exp (-(1 / 2 : ℝ) * y ^ 2) = √(2 * π) := by
    simpa using gaussian_1d_integral (a := 1) zero_lt_one
  rw [h1, h2]
  have hsq : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt (by positivity)
  linarith

/-- Helper: if `t → +∞` and `γ → +∞`, then `t + γ → +∞`. -/
lemma tendsto_add_atTop_of_atTop {t γ : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop) :
    Tendsto (fun n => t n + γ n) atTop atTop :=
  tendsto_atTop_mono' atTop (by filter_upwards [hγ.eventually_ge_atTop 0] with n h; linarith) ht

/-- Pointwise convergence of the rescaled line-chart potential to `(U² + V²) / 2` for ALL
    sequences with `t_n → ∞`, `γ_n → ∞`, `√t_n * ybar_n → 0`. -/
private lemma empV_lineChart_tendsto {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) (p : ℝ × ℝ) :
    Tendsto (fun n => empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))
      atTop (𝓝 ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)) := by
  have htg : Tendsto (fun n => t n + γ n) atTop atTop := tendsto_add_atTop_of_atTop ht hγ
  have hsq_tg : Tendsto (fun n => √(t n + γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp htg
  have hsq_γ : Tendsto (fun n => √(γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hγ
  have hu0 : Tendsto (fun n => p.1 / √(t n + γ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_tg
  have hv0 : Tendsto (fun n => p.2 / √(γ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_γ
  have hq1 : Tendsto (fun n => qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n))) atTop (𝓝 1) := by
    unfold qFactor
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hu0).pow 2
    have h2 := hv0.pow 2
    simpa using (h1.add h2).pow 2
  have hq2_sub : Tendsto (fun n => qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 - 1) atTop (𝓝 0) := by
    simpa using (hq1.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hterm1 : Tendsto (fun n => (t n / (t n + γ n)) *
      ((qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 - 1) * (p.1 ^ 2 / 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |(qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 - 1) * (p.1 ^ 2 / 2)|)
        atTop (𝓝 0) := by
      simpa using (hq2_sub.mul (tendsto_const_nhds (x := p.1 ^ 2 / 2))).abs
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
    rw [Real.norm_eq_abs, abs_mul]
    have hr_le : |t n / (t n + γ n)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [abs_nonneg ((qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 - 1) * (p.1 ^ 2 / 2))]
  have hterm2 : Tendsto (fun n => (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) *
      (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1)) atTop (𝓝 0) := by
    have hprod0 : Tendsto (fun n => |(√(t n) * ybar n) *
        (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1)|) atTop (𝓝 0) := by
      simpa using (hy.mul (hq1.mul (tendsto_const_nhds (x := p.1)))).abs
    refine squeeze_zero_norm' ?_ hprod0
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
    rw [Real.norm_eq_abs]
    have hrearr : (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) *
        (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1) =
        (√(t n) / √(t n + γ n)) * ((√(t n) * ybar n) * (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1)) := by
      ring
    rw [hrearr, abs_mul]
    have hr_le : |√(t n) / √(t n + γ n)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt (by linarith))
    nlinarith [abs_nonneg ((√(t n) * ybar n) * (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1))]
  have heq : (fun n => empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n))) =ᶠ[atTop]
      (fun n => ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2) +
        (t n / (t n + γ n)) * ((qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 - 1) * (p.1 ^ 2 / 2)) -
        (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) *
          (qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) * p.1)) := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
    set q := qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n))
    have hmu : mu (1 + p.1 / √(t n + γ n), p.2 / √(γ n)) = (p.1 / √(t n + γ n)) * q := by
      dsimp [q]; unfold mu qFactor; ring
    have hK : K (1 + p.1 / √(t n + γ n), p.2 / √(γ n)) = (p.1 / √(t n + γ n)) ^ 2 * q ^ 2 / 2 := by
      unfold K; rw [hmu]; ring
    have hD : distSqToStar (1 + p.1 / √(t n + γ n), p.2 / √(γ n)) =
        (p.1 / √(t n + γ n)) ^ 2 + (p.2 / √(γ n)) ^ 2 := by
      unfold distSqToStar; ring
    unfold empV
    rw [hK, hmu, hD]
    have hsq1 : √(t n + γ n) ^ 2 = t n + γ n := sq_sqrt (by linarith)
    have hsq2 : √(γ n) ^ 2 = γ n := sq_sqrt hγn.le
    have hsq3 : √(t n) * √(t n) = t n := mul_self_sqrt htn.le
    have hne1 : √(t n + γ n) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have hne2 : √(γ n) ≠ 0 := (sqrt_pos.mpr hγn).ne'
    have hne3 : t n + γ n ≠ 0 := by linarith
    have ht1 : t n * ((p.1 / √(t n + γ n)) ^ 2 * q ^ 2 / 2) =
        (t n / (t n + γ n)) * (q ^ 2 * (p.1 ^ 2 / 2)) := by
      rw [div_pow, hsq1]; field_simp [hne3]
    have ht2 : t n * (ybar n * (p.1 / √(t n + γ n) * q)) =
        √(t n) * ybar n * (√(t n) / √(t n + γ n)) * (q * p.1) := by
      calc
        t n * (ybar n * (p.1 / √(t n + γ n) * q))
          = (√(t n) * √(t n)) * (ybar n * (p.1 / √(t n + γ n) * q)) := by rw [hsq3]
        _ = √(t n) * ybar n * (√(t n) / √(t n + γ n)) * (q * p.1) := by ring
    have ht3 : γ n / 2 * ((p.1 / √(t n + γ n)) ^ 2 + (p.2 / √(γ n)) ^ 2) =
        (γ n / (t n + γ n)) * (p.1 ^ 2 / 2) + (1 / 2) * p.2 ^ 2 := by
      rw [div_pow, div_pow, hsq1, hsq2]; field_simp [hne3, hγn.ne']
    have hsum1 : t n / (t n + γ n) + γ n / (t n + γ n) = 1 := by
      field_simp [hne3]
    rw [mul_sub, ht1, ht2, ht3]
    calc
      t n / (t n + γ n) * (q ^ 2 * (p.1 ^ 2 / 2)) -
          √(t n) * ybar n * (√(t n) / √(t n + γ n)) * (q * p.1) +
          (γ n / (t n + γ n) * (p.1 ^ 2 / 2) + 1 / 2 * p.2 ^ 2)
        = (t n / (t n + γ n) + γ n / (t n + γ n)) * (p.1 ^ 2 / 2) + 1 / 2 * p.2 ^ 2 +
          t n / (t n + γ n) * ((q ^ 2 - 1) * (p.1 ^ 2 / 2)) -
          √(t n) * ybar n * (√(t n) / √(t n + γ n)) * (q * p.1) := by ring
      _ = 1 / 2 * p.1 ^ 2 + 1 / 2 * p.2 ^ 2 +
          t n / (t n + γ n) * ((q ^ 2 - 1) * (p.1 ^ 2 / 2)) -
          √(t n) * ybar n * (√(t n) / √(t n + γ n)) * (q * p.1) := by rw [hsum1]; ring
  refine Tendsto.congr' heq.symm ?_
  simpa using ((tendsto_const_nhds.add hterm1).sub hterm2)

/-- Helper: rescaled indicator of `U_L` times a continuous function is integrable on `ℝ × ℝ`. -/
private lemma integrable_rescaled_U_L {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    Integrable (fun p : ℝ × ℝ => U_L.indicator g (1 + a * p.1, b * p.2)) := by
  set B : Set (ℝ × ℝ) := Icc (-(a⁻¹ / 8)) (a⁻¹ / 8) ×ˢ Icc (-(b⁻¹ / 8)) (b⁻¹ / 8)
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hcont : Continuous (fun p : ℝ × ℝ => g (1 + a * p.1, b * p.2)) := hg.comp (by fun_prop)
  have hint : Integrable (B.indicator (fun p : ℝ × ℝ => g (1 + a * p.1, b * p.2))) :=
    (hcont.continuousOn.integrableOn_compact hB_comp).integrable_indicator hB_meas
  refine hint.congr (ae_of_all _ fun p => ?_)
  have hiff : p ∈ B ↔ (1 + a * p.1, b * p.2) ∈ U_L := by
    unfold U_L
    simp only [B, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      have ha1 : -(1 / 8 : ℝ) ≤ a * p.1 := by
        have := mul_le_mul_of_nonneg_left h1l ha.le
        rw [mul_neg, mul_div_assoc', mul_inv_cancel₀ ha.ne'] at this; linarith
      have ha2 : a * p.1 ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left h1u ha.le
        rw [mul_div_assoc', mul_inv_cancel₀ ha.ne'] at this; linarith
      have hb1 : -(1 / 8 : ℝ) ≤ b * p.2 := by
        have := mul_le_mul_of_nonneg_left h2l hb.le
        rw [mul_neg, mul_div_assoc', mul_inv_cancel₀ hb.ne'] at this; linarith
      have hb2 : b * p.2 ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left h2u hb.le
        rw [mul_div_assoc', mul_inv_cancel₀ hb.ne'] at this; linarith
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      have ha1 : -(a⁻¹ / 8) ≤ p.1 := by
        have := mul_le_mul_of_nonneg_left (show -(1 / 8 : ℝ) ≤ a * p.1 by linarith) (inv_nonneg.mpr ha.le)
        rw [inv_mul_cancel_left₀ ha.ne'] at this; linarith
      have ha2 : p.1 ≤ a⁻¹ / 8 := by
        have := mul_le_mul_of_nonneg_left (show a * p.1 ≤ 1 / 8 by linarith) (inv_nonneg.mpr ha.le)
        rw [inv_mul_cancel_left₀ ha.ne'] at this; linarith
      have hb1 : -(b⁻¹ / 8) ≤ p.2 := by
        have := mul_le_mul_of_nonneg_left (show -(1 / 8 : ℝ) ≤ b * p.2 by linarith) (inv_nonneg.mpr hb.le)
        rw [inv_mul_cancel_left₀ hb.ne'] at this; linarith
      have hb2 : p.2 ≤ b⁻¹ / 8 := by
        have := mul_le_mul_of_nonneg_left (show b * p.2 ≤ 1 / 8 by linarith) (inv_nonneg.mpr hb.le)
        rw [inv_mul_cancel_left₀ hb.ne'] at this; linarith
      exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  dsimp only
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mp hp)]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mpr hp)]

private lemma measurableSet_rescaledBox (c1 c2 : ℝ) :
    MeasurableSet {p : ℝ × ℝ | |p.1 / c1| ≤ 1 / 8 ∧ |p.2 / c2| ≤ 1 / 8} :=
  (isClosed_le ((continuous_fst.div_const c1).abs) continuous_const).measurableSet.inter
    (isClosed_le ((continuous_snd.div_const c2).abs) continuous_const).measurableSet

/-- **Line-Chart Partition Function Asymptotics (Eq. 4, 2D Laplace)**:
    For ANY `t_n → ∞`, `γ_n → ∞`, `√t_n * ybar_n → 0`,
    `√((t_n + γ_n) * γ_n) * Z_emp (t_n) (γ_n) (ybar_n) U_L → 2 * π`. -/
theorem lineChart_Z_asymp {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_L)
      atTop (𝓝 (2 * π)) := by
  have htg : Tendsto (fun n => t n + γ n) atTop atTop := tendsto_add_atTop_of_atTop ht hγ
  have hsq_tg : Tendsto (fun n => √(t n + γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp htg
  have hsq_γ : Tendsto (fun n => √(γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hγ
  let F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    if |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8 then
      exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))
    else 0
  have heq : (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) U_L) =ᶠ[atTop]
      (fun n => ∫ p : ℝ × ℝ, F n p) := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
    have ha : 0 < (√(t n + γ n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by linarith))
    have hb : 0 < (√(γ n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr hγn)
    have hcont : Continuous (fun w => exp (-empV (t n) (γ n) (ybar n) w)) :=
      Real.continuous_exp.comp (continuous_empV _ _ _).neg
    have hres := integral_prod_affine_of_integrable ha hb
      ((integrableOn_Z_emp (t n) (γ n) (ybar n) U_L_subset_Theta).integrable_indicator measurableSet_U_L)
      (integrable_rescaled_U_L ha hb hcont)
    have hcoeff : ((√(t n + γ n))⁻¹ * (√(γ n))⁻¹)⁻¹ = √((t n + γ n) * γ n) := by
      rw [mul_inv, inv_inv, inv_inv, ← sqrt_mul (by linarith)]
    rw [hcoeff] at hres
    unfold Z_emp
    rw [← MeasureTheory.integral_indicator measurableSet_U_L, ← hres]
    congr 1; ext p
    dsimp [F]
    have hmem : (1 + (√(t n + γ n))⁻¹ * p.1, (√(γ n))⁻¹ * p.2) ∈ U_L ↔
        |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8 := by
      unfold U_L
      simp only [Set.mem_prod, Set.mem_Icc, abs_le, div_eq_inv_mul]
      constructor
      · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    by_cases h : |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Set.indicator_of_mem (hmem.mpr h)]
      simp [div_eq_inv_mul]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), Set.indicator_of_notMem (mt hmem.mp h)]
  refine Tendsto.congr' heq.symm ?_
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    refine ⟨htn, hγn, ?_⟩
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt htn.le]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← tendsto_add_atTop_iff_nat N, ← integral_std_gaussian_2d]
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ => exp 1 * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)) ?_ ?_ ?_ ?_
  · intro k
    have hcont : Continuous (fun p : ℝ × ℝ =>
        exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N))
          (1 + p.1 / √(t (k + N) + γ (k + N)), p.2 / √(γ (k + N))))) :=
      Real.continuous_exp.comp ((continuous_empV _ _ _).comp
        ((continuous_const.add (continuous_fst.div_const _)).prodMk (continuous_snd.div_const _))).neg
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_rescaledBox (√(t (k + N) + γ (k + N))) (√(γ (k + N))))).congr (ae_of_all _ fun p => by
      simp [F, Set.indicator])
  · exact (integrable_exp_neg_quad (by norm_num) (by norm_num)).const_mul (exp 1)
  · intro k
    obtain ⟨htk, hγk, hyk⟩ := hN (k + N) (Nat.le_add_left N k)
    refine ae_of_all _ fun p => ?_
    dsimp [F]
    split_ifs with h
    · rw [abs_of_pos (exp_pos _)]
      have hlow := empV_lineChart_lower (ybar := ybar (k + N)) htk hγk h.1 h.2
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    · rw [abs_zero]; positivity
  · refine ae_of_all _ fun p => ?_
    have hlim_V := (empV_lineChart_tendsto ht hγ hy p).comp (tendsto_add_atTop_nat N)
    have hlim_exp : Tendsto (fun k => exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N))
        (1 + p.1 / √(t (k + N) + γ (k + N)), p.2 / √(γ (k + N))))) atTop
        (𝓝 (exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2))) := by
      have h1 := Real.continuous_exp.continuousAt.tendsto.comp hlim_V.neg
      have h2 : exp (-((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)) =
          exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) := by congr 1; ring
      rw [h2] at h1
      exact h1
    have hev_in : ∀ᶠ k in atTop,
        |p.1 / √(t (k + N) + γ (k + N))| ≤ 1 / 8 ∧ |p.2 / √(γ (k + N))| ≤ 1 / 8 := by
      have hu : Tendsto (fun k => |p.1 / √(t (k + N) + γ (k + N))|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (hsq_tg.comp (tendsto_add_atTop_nat N))).abs
      have hv : Tendsto (fun k => |p.2 / √(γ (k + N))|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (hsq_γ.comp (tendsto_add_atTop_nat N))).abs
      filter_upwards [hu.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
        hv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with k hk1 hk2
      exact ⟨hk1.le, hk2.le⟩
    refine hlim_exp.congr' ?_
    filter_upwards [hev_in] with k hk
    dsimp only [F]
    exact (ite_eq_left_iff.mpr fun hnot => absurd hk hnot).symm

private def lineG1 (t γ ybar : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  if |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8 then
    (1 / 2 : ℝ) * p.1 ^ 2 * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 *
      exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))
  else 0

private def lineG2 (t γ ybar : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  if |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8 then
    p.1 * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) *
      exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))
  else 0

private lemma lineG1_norm_le {t γ ybar : ℕ → ℝ} {n : ℕ}
    (htn : 0 < t n) (hγn : 0 < γ n) (hyn : t n * (ybar n) ^ 2 ≤ 1) (p : ℝ × ℝ) :
    ‖lineG1 t γ ybar n p‖ ≤
      (2 * exp 1) * (p.1 ^ 2 * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)) := by
  dsimp [lineG1]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have hq := (qFactor_bounds h.1 h.2).2
    have hq_nn : 0 ≤ qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) := by unfold qFactor; positivity
    have hlow := empV_lineChart_lower (ybar := ybar n) htn hγn h.1 h.2
    have hexp : exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n))) ≤
        exp 1 * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have hq2 : qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 ≤ 4 := by nlinarith
    have hq4 : (1 / 2 : ℝ) * p.1 ^ 2 * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 ≤ 2 * p.1 ^ 2 := by
      nlinarith [sq_nonneg p.1]
    have := mul_le_mul hq4 hexp (exp_pos _).le (by positivity)
    linarith
  · rw [abs_zero]; positivity

private lemma lineG2_norm_le {t γ ybar : ℕ → ℝ} {n : ℕ}
    (htn : 0 < t n) (hγn : 0 < γ n) (hyn : t n * (ybar n) ^ 2 ≤ 1) (p : ℝ × ℝ) :
    ‖lineG2 t γ ybar n p‖ ≤
      (2 * exp 1) * (|p.1| * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)) := by
  dsimp [lineG2]
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hq := (qFactor_bounds h.1 h.2).2
    have hq_nn : 0 ≤ qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) := by unfold qFactor; positivity
    rw [abs_of_nonneg hq_nn]
    have hlow := empV_lineChart_lower (ybar := ybar n) htn hγn h.1 h.2
    have hexp : exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n))) ≤
        exp 1 * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h1 : |p.1| * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ≤ 2 * |p.1| := by
      nlinarith [abs_nonneg p.1]
    have := mul_le_mul h1 hexp (exp_pos _).le (by positivity)
    linarith
  · rw [abs_zero]; positivity

private lemma lineG1_aestronglyMeasurable (t γ ybar : ℕ → ℝ) (n : ℕ) :
    AEStronglyMeasurable (lineG1 t γ ybar n) volume := by
  have hq : Continuous (fun p : ℝ × ℝ => qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n))) := by
    unfold qFactor
    exact (((continuous_const.add (continuous_fst.div_const _)).pow 2).add
      ((continuous_snd.div_const _).pow 2)).pow 2
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (1 / 2 : ℝ) * p.1 ^ 2 * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) ^ 2 *
      exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))) :=
    (((continuous_const.mul (continuous_fst.pow 2)).mul (hq.pow 2))).mul
      (Real.continuous_exp.comp ((continuous_empV _ _ _).comp
        ((continuous_const.add (continuous_fst.div_const _)).prodMk (continuous_snd.div_const _))).neg)
  exact (hcont.aestronglyMeasurable.indicator (measurableSet_rescaledBox (√(t n + γ n)) (√(γ n)))).congr (ae_of_all _ fun p => by
    simp [lineG1, Set.indicator])

private lemma lineG2_aestronglyMeasurable (t γ ybar : ℕ → ℝ) (n : ℕ) :
    AEStronglyMeasurable (lineG2 t γ ybar n) volume := by
  have hq : Continuous (fun p : ℝ × ℝ => qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n))) := by
    unfold qFactor
    exact (((continuous_const.add (continuous_fst.div_const _)).pow 2).add
      ((continuous_snd.div_const _).pow 2)).pow 2
  have hcont : Continuous (fun p : ℝ × ℝ =>
      p.1 * qFactor (p.1 / √(t n + γ n)) (p.2 / √(γ n)) *
      exp (-empV (t n) (γ n) (ybar n) (1 + p.1 / √(t n + γ n), p.2 / √(γ n)))) :=
    (continuous_fst.mul hq).mul
      (Real.continuous_exp.comp ((continuous_empV _ _ _).comp
        ((continuous_const.add (continuous_fst.div_const _)).prodMk (continuous_snd.div_const _))).neg)
  exact (hcont.aestronglyMeasurable.indicator (measurableSet_rescaledBox (√(t n + γ n)) (√(γ n)))).congr (ae_of_all _ fun p => by
    simp [lineG2, Set.indicator])

private lemma lineG1_tendsto_pi {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0))
    {N : ℕ} (hN : ∀ n ≥ N, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1) :
    Tendsto (fun n => ∫ p : ℝ × ℝ, lineG1 t γ ybar n p) atTop (𝓝 π) := by
  have htg : Tendsto (fun n => t n + γ n) atTop atTop := tendsto_add_atTop_of_atTop ht hγ
  have hsq_tg : Tendsto (fun n => √(t n + γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp htg
  have hsq_γ : Tendsto (fun n => √(γ n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hγ
  rw [← tendsto_add_atTop_iff_nat N, ← integral_std_gaussian_2d_u2]
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ => (2 * exp 1) * (p.1 ^ 2 * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2)))
    (fun k => lineG1_aestronglyMeasurable t γ ybar (k + N))
    ((integrable_sq_mul_exp_neg_quad (by norm_num) (by norm_num)).const_mul (2 * exp 1))
    (fun k => by
      obtain ⟨htk, hγk, hyk⟩ := hN (k + N) (Nat.le_add_left N k)
      exact ae_of_all _ fun p => lineG1_norm_le htk hγk hyk p) ?_
  refine ae_of_all _ fun p => ?_
  have hlim_V := (empV_lineChart_tendsto ht hγ hy p).comp (tendsto_add_atTop_nat N)
  have hu : Tendsto (fun k => p.1 / √(t (k + N) + γ (k + N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsq_tg.comp (tendsto_add_atTop_nat N))
  have hv : Tendsto (fun k => p.2 / √(γ (k + N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsq_γ.comp (tendsto_add_atTop_nat N))
  have hq1 : Tendsto (fun k => qFactor (p.1 / √(t (k + N) + γ (k + N))) (p.2 / √(γ (k + N)))) atTop (𝓝 1) := by
    unfold qFactor
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hu).pow 2 |>.add (hv.pow 2)).pow 2
  have hlim_exp : Tendsto (fun k => exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N))
      (1 + p.1 / √(t (k + N) + γ (k + N)), p.2 / √(γ (k + N))))) atTop
      (𝓝 (exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2))) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp hlim_V.neg
    have h2 : exp (-((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)) =
        exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2) := by congr 1; ring
    rw [h2] at h1
    exact h1
  have hlim_full : Tendsto (fun k => (1 / 2 : ℝ) * p.1 ^ 2 *
      qFactor (p.1 / √(t (k + N) + γ (k + N))) (p.2 / √(γ (k + N))) ^ 2 *
      exp (-empV (t (k + N)) (γ (k + N)) (ybar (k + N))
        (1 + p.1 / √(t (k + N) + γ (k + N)), p.2 / √(γ (k + N))))) atTop
      (𝓝 ((1 / 2 : ℝ) * p.1 ^ 2 * exp (-(1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2))) := by
    simpa using (tendsto_const_nhds.mul (hq1.pow 2)).mul hlim_exp
  have hev_in : ∀ᶠ k in atTop,
      |p.1 / √(t (k + N) + γ (k + N))| ≤ 1 / 8 ∧ |p.2 / √(γ (k + N))| ≤ 1 / 8 := by
    filter_upwards [hu.abs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hv.abs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with k hk1 hk2
    exact ⟨by simpa using hk1.le, by simpa using hk2.le⟩
  refine hlim_full.congr' ?_
  filter_upwards [hev_in] with k hk
  dsimp only [lineG1]
  exact (ite_eq_left_iff.mpr fun hnot => absurd hk hnot).symm

/-- **Line-Chart Numerator Asymptotics (Eq. 5, 2D Laplace)**:
    For ANY `t_n → ∞`, `γ_n → ∞`, `√t_n * ybar_n → 0`,
    `√((t_n + γ_n) * γ_n) * N_emp (t_n) (γ_n) (ybar_n) U_L - (t_n / (t_n + γ_n)) * π → 0`. -/
theorem lineChart_N_asymp {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_L -
      (t n / (t n + γ n)) * π) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    refine ⟨htn, hγn, ?_⟩
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt htn.le]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hG1_tend : Tendsto (fun n => ∫ p : ℝ × ℝ, lineG1 t γ ybar n p) atTop (𝓝 π) :=
    lineG1_tendsto_pi ht hγ hy hN
  set M2 : ℝ := ∫ p : ℝ × ℝ, (2 * exp 1) * (|p.1| * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2))
  have hG2_bdd : ∀ᶠ n in atTop, |∫ p : ℝ × ℝ, lineG2 t γ ybar n p| ≤ M2 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨htn, hγn, hyn⟩ := hN n hn
    have hbound_int : Integrable (fun p : ℝ × ℝ =>
        (2 * exp 1) * (|p.1| * exp (-(1 / 16 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.2 ^ 2))) :=
      (integrable_abs_mul_exp_neg_quad (by norm_num) (by norm_num)).const_mul (2 * exp 1)
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hbound_int (ae_of_all _ fun p => lineG2_norm_le htn hγn hyn p)
  have heq : (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) U_L - (t n / (t n + γ n)) * π) =ᶠ[atTop]
      (fun n => (t n / (t n + γ n)) * ((∫ p : ℝ × ℝ, lineG1 t γ ybar n p) - π) -
        (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) * (∫ p : ℝ × ℝ, lineG2 t γ ybar n p)) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨htn, hγn, hyn⟩ := hN n hn
    have ha : 0 < (√(t n + γ n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by linarith))
    have hb : 0 < (√(γ n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr hγn)
    have hcontN : Continuous (fun w => t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)) :=
      (continuous_const.mul (continuous_K.sub (continuous_const.mul continuous_mu))).mul
        (Real.continuous_exp.comp (continuous_empV _ _ _).neg)
    have hres := integral_prod_affine_of_integrable ha hb
      ((integrableOn_N_emp (t n) (γ n) (ybar n) U_L_subset_Theta).integrable_indicator measurableSet_U_L)
      (integrable_rescaled_U_L ha hb hcontN)
    have hcoeff : ((√(t n + γ n))⁻¹ * (√(γ n))⁻¹)⁻¹ = √((t n + γ n) * γ n) := by
      rw [mul_inv, inv_inv, inv_inv, ← sqrt_mul (by linarith)]
    rw [hcoeff] at hres
    unfold N_emp
    rw [← MeasureTheory.integral_indicator measurableSet_U_L, ← hres]
    have hint1 : Integrable (lineG1 t γ ybar n) :=
      Integrable.mono' ((integrable_sq_mul_exp_neg_quad (by norm_num) (by norm_num)).const_mul (2 * exp 1))
        (lineG1_aestronglyMeasurable t γ ybar n) (ae_of_all _ fun p => lineG1_norm_le htn hγn hyn p)
    have hint2 : Integrable (lineG2 t γ ybar n) :=
      Integrable.mono' ((integrable_abs_mul_exp_neg_quad (by norm_num) (by norm_num)).const_mul (2 * exp 1))
        (lineG2_aestronglyMeasurable t γ ybar n) (ae_of_all _ fun p => lineG2_norm_le htn hγn hyn p)
    have hsplit : (fun p : ℝ × ℝ =>
        U_L.indicator (fun w => t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w))
          (1 + (√(t n + γ n))⁻¹ * p.1, (√(γ n))⁻¹ * p.2)) =
        fun p : ℝ × ℝ => (t n / (t n + γ n)) * lineG1 t γ ybar n p -
          (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) * lineG2 t γ ybar n p := by
      ext p
      have hmem : (1 + (√(t n + γ n))⁻¹ * p.1, (√(γ n))⁻¹ * p.2) ∈ U_L ↔
          |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8 := by
        unfold U_L
        simp only [Set.mem_prod, Set.mem_Icc, abs_le, div_eq_inv_mul]
        constructor
        · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      dsimp [lineG1, lineG2]
      by_cases h : |p.1 / √(t n + γ n)| ≤ 1 / 8 ∧ |p.2 / √(γ n)| ≤ 1 / 8
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn), Set.indicator_of_mem (hmem.mpr h)]
        simp only [div_eq_inv_mul]
        set q := qFactor ((√(t n + γ n))⁻¹ * p.1) ((√(γ n))⁻¹ * p.2)
        have hmu : mu (1 + (√(t n + γ n))⁻¹ * p.1, (√(γ n))⁻¹ * p.2) =
            ((√(t n + γ n))⁻¹ * p.1) * q := by
          dsimp [q]; unfold mu qFactor; ring
        have hK : K (1 + (√(t n + γ n))⁻¹ * p.1, (√(γ n))⁻¹ * p.2) =
            ((√(t n + γ n))⁻¹ * p.1) ^ 2 * q ^ 2 / 2 := by
          unfold K; rw [hmu]; ring
        rw [hK, hmu]
        have hsq1 : √(t n + γ n) ^ 2 = t n + γ n := sq_sqrt (by linarith)
        have hsq3 : √(t n) * √(t n) = t n := mul_self_sqrt htn.le
        have hne1 : √(t n + γ n) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
        have hne3 : t n + γ n ≠ 0 := by linarith
        have ht1 : t n * (((√(t n + γ n))⁻¹ * p.1) ^ 2 * q ^ 2 / 2) =
            (t n / (t n + γ n)) * ((1 / 2 : ℝ) * p.1 ^ 2 * q ^ 2) := by
          rw [mul_pow, inv_pow, hsq1]; field_simp [hne3]
        have ht2 : t n * (ybar n * ((√(t n + γ n))⁻¹ * p.1 * q)) =
            (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) * (p.1 * q) := by
          calc
            t n * (ybar n * ((√(t n + γ n))⁻¹ * p.1 * q))
              = (√(t n) * √(t n)) * (ybar n * ((√(t n + γ n))⁻¹ * p.1 * q)) := by rw [hsq3]
            _ = (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) * (p.1 * q) := by
                rw [div_eq_mul_inv]; ring
        rw [mul_sub, ht1, ht2]; ring
      · rw [if_neg h, if_neg h, Set.indicator_of_notMem (mt hmem.mp h)]; ring
    rw [hsplit, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun n => (t n / (t n + γ n)) * ((∫ p : ℝ × ℝ, lineG1 t γ ybar n p) - π)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |(∫ p : ℝ × ℝ, lineG1 t γ ybar n p) - π|) atTop (𝓝 0) := by
      simpa using (hG1_tend.sub (tendsto_const_nhds (x := π))).abs
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n htn hγn
    rw [Real.norm_eq_abs, abs_mul]
    have hr : |t n / (t n + γ n)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [abs_nonneg ((∫ p : ℝ × ℝ, lineG1 t γ ybar n p) - π)]
  have h2 : Tendsto (fun n => (√(t n) * ybar n) * (√(t n) / √(t n + γ n)) * (∫ p : ℝ × ℝ, lineG2 t γ ybar n p))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hy.abs.mul (tendsto_const_nhds (x := M2))))
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0, hG2_bdd] with n htn hγn hb2
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hr : |√(t n) / √(t n + γ n)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt (by linarith))
    have h1' : |√(t n) * ybar n| * |√(t n) / √(t n + γ n)| ≤ |√(t n)| * |ybar n| := by
      rw [abs_mul]; nlinarith [mul_nonneg (abs_nonneg (√(t n))) (abs_nonneg (ybar n))]
    exact mul_le_mul h1' hb2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  simpa using h1.sub h2

/-! ### 5. Uniform Complement Negligibility (`Tail1` and `Tail2`) -/

/-- On `Tail1`, `K(w) ≥ (w₁ - 1)² / 6`. -/
private lemma K_ge_on_Tail1 {w : ℝ × ℝ} (hw : w ∈ Tail1) :
    (w.1 - 1) ^ 2 / 6 ≤ K w := by
  have h1 := (abs_le.mp hw.2.1).1
  have hr2 : (49 / 64 : ℝ) ≤ w.1 ^ 2 + w.2 ^ 2 := by nlinarith [sq_nonneg w.2]
  have hr4 : (49 / 64 : ℝ) ^ 2 ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 2 := by nlinarith
  have hr8 : (1 / 3 : ℝ) ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by
    have hsq4 : ((w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 = (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by ring
    nlinarith
  unfold K mu
  have hsq : ((w.1 - 1) * (w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 / 2 =
      (w.1 - 1) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) ^ 4 / 2 := by ring
  rw [hsq]
  nlinarith [sq_nonneg (w.1 - 1)]

/-- On `Tail1`, `empV t γ ybar w ≥ ((t+γ)/12)(w₁-1)² + (γ/4) w₂² + γ/256 - t ybar²`. -/
private lemma empV_ge_on_Tail1 {t γ : ℝ} (ybar : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    {w : ℝ × ℝ} (hw : w ∈ Tail1) :
    ((t + γ) / 12) * (w.1 - 1) ^ 2 + (γ / 4) * w.2 ^ 2 + γ / 256 - t * ybar ^ 2 ≤
      empV t γ ybar w := by
  have hemp := empirical_fluctuation_lower_bound ybar w
  have hK := K_ge_on_Tail1 hw
  have hw2 : (1 / 64 : ℝ) ≤ w.2 ^ 2 := by
    have : (1 / 8 : ℝ) < |w.2| := hw.2.2
    have := sq_lt_sq.mpr (show |(1 / 8 : ℝ)| < |w.2| by simpa using this)
    linarith
  unfold empV distSqToStar
  have h1 : t * ((1 / 2) * K w - ybar ^ 2) ≤ t * (K w - ybar * mu w) :=
    mul_le_mul_of_nonneg_left hemp ht.le
  nlinarith [sq_nonneg (w.1 - 1)]

/-- **Tail1 `Z_emp` Negligibility**: `√((t_n + γ_n) γ_n) * Z_emp Tail1 → 0` unconditionally. -/
theorem tail1_Z_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Tail1) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    refine ⟨htn, hγn, ?_⟩
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt htn.le]
    linarith
  have hdom : Tendsto (fun n => (exp 1 * (4 * √3 * π)) * exp (-(γ n) / 256)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(γ n) / 256) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hγ).atBot_div_const (by norm_num)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n _ _
    exact mul_nonneg (sqrt_nonneg _) (Z_emp_nonneg _ _ _ _)
  · filter_upwards [hev] with n ⟨htn, hγn, hyn⟩
    have hle : Z_emp (t n) (γ n) (ybar n) Tail1 ≤
        (exp 1 * exp (-(γ n) / 256)) *
          ∫ w : ℝ × ℝ, exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2) * exp (-(γ n / 4) * w.2 ^ 2) := by
      unfold Z_emp
      rw [← MeasureTheory.integral_indicator measurableSet_Tail1, ← integral_const_mul]
      refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun w => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) w) ?_ ?_
      · rw [Measure.volume_eq_prod]
        have hx : Integrable (fun x : ℝ => exp (-((t n + γ n) / 12) * (x - 1) ^ 2)) := by
          simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by linarith : 0 < (t n + γ n) / 12)).comp_add_right (-1 : ℝ)
        have hy' : Integrable (fun y : ℝ => exp (-(γ n / 4) * y ^ 2)) :=
          integrable_exp_neg_mul_sq (by linarith)
        exact (hx.mul_prod hy').const_mul _
      · refine ae_of_all _ fun w => ?_
        dsimp only
        by_cases hw : w ∈ Tail1
        · rw [Set.indicator_of_mem hw]
          have hv := empV_ge_on_Tail1 (ybar n) htn hγn hw
          rw [← exp_add, ← exp_add, ← exp_add]
          exact exp_le_exp.mpr (by linarith)
        · rw [Set.indicator_of_notMem hw]; positivity
    have hint_eval : (∫ w : ℝ × ℝ, exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2) * exp (-(γ n / 4) * w.2 ^ 2)) =
        (4 * √3 * π) / √((t n + γ n) * γ n) := by
      rw [Measure.volume_eq_prod]
      rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => exp (-((t n + γ n) / 12) * (x - 1) ^ 2))
        (g := fun y : ℝ => exp (-(γ n / 4) * y ^ 2))]
      have hx : ∫ x : ℝ, exp (-((t n + γ n) / 12) * (x - 1) ^ 2) = √(12 * π / (t n + γ n)) := by
        have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun x : ℝ => exp (-((t n + γ n) / 12) * x ^ 2)) (-1 : ℝ)
        simp only [← sub_eq_add_neg] at htr
        rw [htr]
        have h := integral_gaussian ((t n + γ n) / 12)
        have hd : π / ((t n + γ n) / 12) = 12 * π / (t n + γ n) := by field_simp [(by linarith : t n + γ n ≠ 0)]
        simpa [hd] using h
      have hy' : ∫ y : ℝ, exp (-(γ n / 4) * y ^ 2) = √(4 * π / γ n) := by
        have h := integral_gaussian (γ n / 4)
        have hd : π / (γ n / 4) = 4 * π / γ n := by field_simp [hγn.ne']
        simpa [hd] using h
      rw [hx, hy', ← sqrt_mul (by positivity)]
      have hmul : (12 * π / (t n + γ n)) * (4 * π / γ n) = (4 * √3 * π) ^ 2 / ((t n + γ n) * γ n) := by
        have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
        field_simp [(by linarith : t n + γ n ≠ 0), hγn.ne']
        nlinarith [h3]
      rw [hmul, sqrt_div (by positivity), sqrt_sq (by positivity)]
    rw [hint_eval] at hle
    have hsq_pos : 0 < √((t n + γ n) * γ n) := sqrt_pos.mpr (by positivity)
    calc
      √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Tail1
        ≤ √((t n + γ n) * γ n) * (exp 1 * exp (-(γ n) / 256) * ((4 * √3 * π) / √((t n + γ n) * γ n))) :=
            mul_le_mul_of_nonneg_left hle hsq_pos.le
      _ = exp 1 * (4 * √3 * π) * exp (-(γ n) / 256) := by
            field_simp [hsq_pos.ne']

/-- **Tail1 `N_emp` Negligibility**: `√((t_n + γ_n) γ_n) * N_emp Tail1 → 0` unconditionally. -/
theorem tail1_N_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Tail1) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ |√(t n) * ybar n| ≤ 1 ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt htn.le]
    exact ⟨htn, hγn, habs.le, by linarith⟩
  have hdom : Tendsto (fun n => (exp 1 * (24567 * (4 * √3 * π))) * exp (-(γ n) / 256)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(γ n) / 256) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hγ).atBot_div_const (by norm_num)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hev] with n ⟨htn, hγn, habsn, hyn⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hnorm : |N_emp (t n) (γ n) (ybar n) Tail1| ≤
      (exp 1 * exp (-(γ n) / 256)) *
        ∫ w : ℝ × ℝ, ((4081 * (t n + γ n) * (w.1 - 1) ^ 2 + 81) *
          exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2)) * exp (-(γ n / 4) * w.2 ^ 2) := by
    unfold N_emp
    rw [← MeasureTheory.integral_indicator measurableSet_Tail1, ← integral_const_mul]
    have hbound_int : Integrable (fun w : ℝ × ℝ =>
        (exp 1 * exp (-(γ n) / 256)) *
          (((4081 * (t n + γ n) * (w.1 - 1) ^ 2 + 81) *
            exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2)) * exp (-(γ n / 4) * w.2 ^ 2))) := by
      rw [Measure.volume_eq_prod]
      have hx1 : Integrable (fun x : ℝ => (x - 1) ^ 2 * exp (-((t n + γ n) / 12) * (x - 1) ^ 2)) := by
        have hpos := integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < (t n + γ n) / 12) (by norm_num : (-1 : ℝ) < 2)
        have hcongr : Integrable (fun x : ℝ => x ^ 2 * exp (-((t n + γ n) / 12) * x ^ 2)) :=
          hpos.congr (ae_of_all _ fun x => by simp)
        simpa [sub_eq_add_neg] using hcongr.comp_add_right (-1 : ℝ)
      have hx0 : Integrable (fun x : ℝ => exp (-((t n + γ n) / 12) * (x - 1) ^ 2)) := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by linarith : 0 < (t n + γ n) / 12)).comp_add_right (-1 : ℝ)
      have hy' : Integrable (fun y : ℝ => exp (-(γ n / 4) * y ^ 2)) :=
        integrable_exp_neg_mul_sq (by linarith)
      have hx : Integrable (fun x : ℝ => (4081 * (t n + γ n) * (x - 1) ^ 2 + 81) *
          exp (-((t n + γ n) / 12) * (x - 1) ^ 2)) := by
        have hsum := (hx1.const_mul (4081 * (t n + γ n))).add (hx0.const_mul 81)
        refine hsum.congr (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]
        ring
      exact (hx.mul_prod hy').const_mul _
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hbound_int ?_
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ Tail1
    · rw [Set.indicator_of_mem hw, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hTheta : w.1 ^ 2 + w.2 ^ 2 ≤ 9 := hw.1
      have hr4 : (w.1 ^ 2 + w.2 ^ 2) ^ 2 ≤ 81 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have hK_ub : K w ≤ 4000 * (w.1 - 1) ^ 2 := by
        unfold K mu
        have : ((w.1 - 1) * (w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 / 2 =
            (w.1 - 1) ^ 2 * ((w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 / 2 := by ring
        rw [this]
        have : ((w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 ≤ 6561 := by nlinarith [sq_nonneg (w.1 ^ 2 + w.2 ^ 2)]
        nlinarith [sq_nonneg (w.1 - 1)]
      have hmu_ub : |mu w| ≤ 81 * |w.1 - 1| := by
        unfold mu
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w.1 ^ 2 + w.2 ^ 2))]
        nlinarith [abs_nonneg (w.1 - 1)]
      have hpref : |t n * (K w - ybar n * mu w)| ≤ 4081 * (t n + γ n) * (w.1 - 1) ^ 2 + 81 := by
        rw [abs_mul, abs_of_pos htn]
        have htri : |K w - ybar n * mu w| ≤ K w + |ybar n| * |mu w| := by
          calc
            |K w - ybar n * mu w| ≤ |K w| + |ybar n * mu w| := abs_sub _ _
            _ = K w + |ybar n| * |mu w| := by rw [abs_of_nonneg (K_nonneg w), abs_mul]
        have hsqrt_le : √(t n) * |w.1 - 1| ≤ 1 + (t n + γ n) * (w.1 - 1) ^ 2 := by
          have hsq : 0 ≤ (√(t n) * |w.1 - 1| - 1) ^ 2 := sq_nonneg _
          have h1 : (√(t n) * |w.1 - 1|) ^ 2 = t n * (w.1 - 1) ^ 2 := by
            rw [mul_pow, sq_sqrt htn.le, sq_abs]
          nlinarith [sq_nonneg (w.1 - 1)]
        have hty : t n * |ybar n| * |w.1 - 1| ≤ 1 + (t n + γ n) * (w.1 - 1) ^ 2 := by
          have h1 : t n * |ybar n| = |√(t n) * ybar n| * √(t n) := by
            rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
            have hsq := mul_self_sqrt htn.le
            calc
              t n * |ybar n| = (√(t n) * √(t n)) * |ybar n| := by rw [hsq]
              _ = √(t n) * |ybar n| * √(t n) := by ring
          rw [h1]
          have h2 : |√(t n) * ybar n| * √(t n) * |w.1 - 1| ≤ 1 * (√(t n) * |w.1 - 1|) := by
            have := mul_le_mul_of_nonneg_right habsn (mul_nonneg (sqrt_nonneg (t n)) (abs_nonneg (w.1 - 1)))
            linarith
          linarith
        nlinarith [mul_le_mul_of_nonneg_left htri htn.le,
          mul_le_mul_of_nonneg_left hmu_ub (mul_nonneg htn.le (abs_nonneg (ybar n))),
          sq_nonneg (w.1 - 1)]
      have hv := empV_ge_on_Tail1 (ybar n) htn hγn hw
      have hexp : exp (-empV (t n) (γ n) (ybar n) w) ≤
          (exp 1 * exp (-(γ n) / 256)) *
            (exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2) * exp (-(γ n / 4) * w.2 ^ 2)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith)
      have := mul_le_mul hpref hexp (exp_pos _).le (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
  have hint_eval : (∫ w : ℝ × ℝ, ((4081 * (t n + γ n) * (w.1 - 1) ^ 2 + 81) *
      exp (-((t n + γ n) / 12) * (w.1 - 1) ^ 2)) * exp (-(γ n / 4) * w.2 ^ 2)) =
      (24567 * (4 * √3 * π)) / √((t n + γ n) * γ n) := by
    rw [Measure.volume_eq_prod]
    rw [MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => (4081 * (t n + γ n) * (x - 1) ^ 2 + 81) * exp (-((t n + γ n) / 12) * (x - 1) ^ 2))
      (g := fun y : ℝ => exp (-(γ n / 4) * y ^ 2))]
    set a := (t n + γ n) / 6
    have ha : 0 < a := by positivity
    have hx_split : (∫ x : ℝ, (4081 * (t n + γ n) * (x - 1) ^ 2 + 81) *
        exp (-((t n + γ n) / 12) * (x - 1) ^ 2)) =
        4081 * (t n + γ n) * (∫ x : ℝ, x ^ 2 * exp (-(a / 2) * x ^ 2)) +
        81 * (∫ x : ℝ, exp (-(a / 2) * x ^ 2)) := by
      have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x : ℝ => (4081 * (t n + γ n) * x ^ 2 + 81) * exp (-(a / 2) * x ^ 2)) (-1 : ℝ)
      simp only [← sub_eq_add_neg] at htr
      have ha2 : a / 2 = (t n + γ n) / 12 := by dsimp [a]; ring
      rw [← ha2, htr]
      have h1 : Integrable (fun x : ℝ => 4081 * (t n + γ n) * (x ^ 2 * exp (-(a / 2) * x ^ 2))) := by
        have hpos := integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < a / 2) (by norm_num : (-1 : ℝ) < 2)
        exact (hpos.congr (ae_of_all _ fun x => by simp)).const_mul _
      have h2 : Integrable (fun x : ℝ => 81 * exp (-(a / 2) * x ^ 2)) :=
        (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul 81
      have hfun : (fun x : ℝ => (4081 * (t n + γ n) * x ^ 2 + 81) * exp (-(a / 2) * x ^ 2)) =
          fun x : ℝ => 4081 * (t n + γ n) * (x ^ 2 * exp (-(a / 2) * x ^ 2)) + 81 * exp (-(a / 2) * x ^ 2) := by
        ext x; ring
      rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul]
    rw [hx_split, gaussian_1d_second_moment ha, gaussian_1d_integral ha]
    have hcoeff : 4081 * (t n + γ n) * (1 / a) + 81 = 24567 := by
      dsimp [a]; field_simp [(by linarith : t n + γ n ≠ 0)]; ring
    have ha_div : 2 * π / a = 12 * π / (t n + γ n) := by
      dsimp [a]; field_simp [(by linarith : t n + γ n ≠ 0)]; ring
    have hy' : ∫ y : ℝ, exp (-(γ n / 4) * y ^ 2) = √(4 * π / γ n) := by
      have h := integral_gaussian (γ n / 4)
      have hd : π / (γ n / 4) = 4 * π / γ n := by field_simp [hγn.ne']
      simpa [hd] using h
    rw [hy', ha_div]
    have hmul_sq : √(12 * π / (t n + γ n)) * √(4 * π / γ n) = (4 * √3 * π) / √((t n + γ n) * γ n) := by
      rw [← sqrt_mul (by positivity)]
      have hmul : (12 * π / (t n + γ n)) * (4 * π / γ n) = (4 * √3 * π) ^ 2 / ((t n + γ n) * γ n) := by
        have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
        field_simp [(by linarith : t n + γ n ≠ 0), hγn.ne']
        nlinarith [h3]
      rw [hmul, sqrt_div (by positivity), sqrt_sq (by positivity)]
    calc
      (4081 * (t n + γ n) * (1 / a * √(12 * π / (t n + γ n))) + 81 * √(12 * π / (t n + γ n))) * √(4 * π / γ n)
        = (4081 * (t n + γ n) * (1 / a) + 81) * (√(12 * π / (t n + γ n)) * √(4 * π / γ n)) := by ring
      _ = 24567 * ((4 * √3 * π) / √((t n + γ n) * γ n)) := by rw [hcoeff, hmul_sq]
      _ = 24567 * (4 * √3 * π) / √((t n + γ n) * γ n) := by ring
  rw [hint_eval] at hnorm
  have hsq_pos : 0 < √((t n + γ n) * γ n) := sqrt_pos.mpr (by positivity)
  calc
    √((t n + γ n) * γ n) * |N_emp (t n) (γ n) (ybar n) Tail1|
      ≤ √((t n + γ n) * γ n) * (exp 1 * exp (-(γ n) / 256) * (24567 * (4 * √3 * π) / √((t n + γ n) * γ n))) :=
          mul_le_mul_of_nonneg_left hnorm hsq_pos.le
    _ = exp 1 * (24567 * (4 * √3 * π)) * exp (-(γ n) / 256) := by
          field_simp [hsq_pos.ne']

/-- On `Tail2`, `empV t γ ybar w ≥ t / 65536 + γ / 128 - t * ybar²`. -/
private lemma empV_ge_on_Tail2 {t γ : ℝ} (ybar : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    {w : ℝ × ℝ} (hw : w ∈ Tail2) :
    t / 65536 + γ / 128 - t * ybar ^ 2 ≤ empV t γ ybar w := by
  have hemp := empirical_fluctuation_lower_bound ybar w
  have hw1 : (1 / 64 : ℝ) ≤ (w.1 - 1) ^ 2 := by
    have : (1 / 8 : ℝ) < |w.1 - 1| := hw.2.1
    have := sq_lt_sq.mpr (show |(1 / 8 : ℝ)| < |w.1 - 1| by simpa using this)
    linarith
  have hr4 : (1 / 16 : ℝ) ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 2 := by
    have h0 : (1 / 4 : ℝ) < w.1 ^ 2 + w.2 ^ 2 := hw.2.2
    nlinarith
  have hr8 : (1 / 256 : ℝ) ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by
    have hsq4 : ((w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 = (w.1 ^ 2 + w.2 ^ 2) ^ 4 := by ring
    nlinarith
  have hK : (1 / 32768 : ℝ) ≤ K w := by
    unfold K mu
    have hsq : ((w.1 - 1) * (w.1 ^ 2 + w.2 ^ 2) ^ 2) ^ 2 / 2 =
        (w.1 - 1) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) ^ 4 / 2 := by ring
    rw [hsq]
    nlinarith
  have hD : (1 / 64 : ℝ) ≤ distSqToStar w := by
    unfold distSqToStar; linarith [sq_nonneg w.2]
  unfold empV
  have h1 : t * ((1 / 2) * K w - ybar ^ 2) ≤ t * (K w - ybar * mu w) :=
    mul_le_mul_of_nonneg_left hemp ht.le
  nlinarith

/-- Helper: `x^k * exp(-c * x) → 0` as `x → +∞` for `c > 0`. -/
lemma tendsto_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * exp (-c * x)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ => (c * x) ^ k * exp (-(c * x))) atTop (𝓝 0) :=
    h1.comp (tendsto_id.const_mul_atTop hc)
  have h3 : Tendsto (fun x : ℝ => (c ^ k)⁻¹ * ((c * x) ^ k * exp (-(c * x)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h2
  refine h3.congr fun x => ?_
  rw [mul_pow, neg_mul]
  field_simp [hc.ne']

/-- **Tail2 `Z_emp` Negligibility**: `√((t_n + γ_n) γ_n) * Z_emp Tail2 → 0` unconditionally. -/
theorem tail2_Z_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * Z_emp (t n) (γ n) (ybar n) Tail2) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 0 < γ n ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    refine ⟨htn, hγn, ?_⟩
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt htn.le]
    linarith
  have hdom : Tendsto (fun n => (36 * exp 1) *
      ((t n + γ n) * exp (-(1 / 65536 : ℝ) * (t n + γ n)))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_mul (c := 1 / 65536) (by norm_num) 1).comp
      (tendsto_add_atTop_of_atTop ht hγ)
    simpa [pow_one] using tendsto_const_nhds.mul h1
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [ht.eventually_gt_atTop 0, hγ.eventually_gt_atTop 0] with n _ _
    exact mul_nonneg (sqrt_nonneg _) (Z_emp_nonneg _ _ _ _)
  · filter_upwards [hev] with n ⟨htn, hγn, hyn⟩
    have hvol : volume.real Tail2 ≤ 36 := volume_real_le_36 Tail2_subset_Theta
    have hfin2 : volume Tail2 ≠ ⊤ :=
      ne_top_of_le_ne_top volume_Theta_ne_top (measure_mono Tail2_subset_Theta)
    have hZ : Z_emp (t n) (γ n) (ybar n) Tail2 ≤
        36 * (exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n))) := by
      unfold Z_emp
      have hpt : ∀ w ∈ Tail2, exp (-empV (t n) (γ n) (ybar n) w) ≤
          exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) := by
        intro w hw
        have hv := empV_ge_on_Tail2 (ybar n) htn hγn hw
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith)
      have hint_const : IntegrableOn (fun _ : ℝ × ℝ => exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n))) Tail2 :=
        integrableOn_const hfin2
      have h1 := setIntegral_mono_on (integrableOn_Z_emp _ _ _ Tail2_subset_Theta) hint_const measurableSet_Tail2 hpt
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hvol (by positivity))
    have hsq_le : √((t n + γ n) * γ n) ≤ t n + γ n := by
      calc
        √((t n + γ n) * γ n) ≤ √((t n + γ n) * (t n + γ n)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        _ = t n + γ n := sqrt_mul_self (by linarith)
    have := mul_le_mul hsq_le hZ (Z_emp_nonneg _ _ _ _) (by linarith)
    linarith

/-- **Tail2 `N_emp` Negligibility**: `√((t_n + γ_n) γ_n) * N_emp Tail2 → 0` unconditionally. -/
theorem tail2_N_negligible {t γ ybar : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hγ : Tendsto γ atTop atTop)
    (hy : Tendsto (fun n => √(t n) * ybar n) atTop (𝓝 0)) :
    Tendsto (fun n => √((t n + γ n) * γ n) * N_emp (t n) (γ n) (ybar n) Tail2) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, 1 ≤ t n ∧ 0 < γ n ∧ |ybar n| ≤ 1 ∧ t n * (ybar n) ^ 2 ≤ 1 := by
    filter_upwards [ht.eventually_ge_atTop 1, hγ.eventually_gt_atTop 0,
      hy.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n htn hγn hyn
    have habs : |√(t n) * ybar n| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyn
    have hsq : (√(t n) * ybar n) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |√(t n) * ybar n| ≤ |1| by simpa using habs.le)
      linarith
    have hmul : (√(t n) * ybar n) ^ 2 = t n * (ybar n) ^ 2 := by rw [mul_pow, sq_sqrt (by linarith)]
    have hy1 : |ybar n| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at habs
      have hsq1 : (1 : ℝ) ≤ √(t n) := by rw [← sqrt_one]; exact Real.sqrt_le_sqrt htn
      nlinarith [abs_nonneg (ybar n)]
    exact ⟨htn, hγn, hy1, by linarith⟩
  have hdom : Tendsto (fun n => (36 * 53000 * exp 1) *
      ((t n + γ n) ^ 2 * exp (-(1 / 65536 : ℝ) * (t n + γ n)))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_mul (c := 1 / 65536) (by norm_num) 2).comp
      (tendsto_add_atTop_of_atTop ht hγ)
    simpa using tendsto_const_nhds.mul h1
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hev] with n ⟨htn, hγn, hy1, hyn⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hfin2 : volume Tail2 ≠ ⊤ :=
    ne_top_of_le_ne_top volume_Theta_ne_top (measure_mono Tail2_subset_Theta)
  have hvol : volume.real Tail2 ≤ 36 := volume_real_le_36 Tail2_subset_Theta
  have hN_ub : |N_emp (t n) (γ n) (ybar n) Tail2| ≤
      36 * (53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n))) := by
    unfold N_emp
    have hbound : ∀ w ∈ Tail2, ‖t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)‖ ≤
        53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) := by
      intro w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < t n), abs_of_pos (exp_pos _)]
      have hTheta : w.1 ^ 2 + w.2 ^ 2 ≤ 9 := hw.1
      have hbox := Theta_subset_box hw.1
      have hw1_abs : |w.1 - 1| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [hbox.1.1, hbox.1.2]
      have hr4 : (w.1 ^ 2 + w.2 ^ 2) ^ 2 ≤ 81 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have hmu : |mu w| ≤ 324 := by
        unfold mu
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w.1 ^ 2 + w.2 ^ 2))]
        nlinarith [abs_nonneg (w.1 - 1)]
      have hK : K w ≤ 52488 := by
        unfold K; have := sq_le_sq.mpr (show |mu w| ≤ |324| by simpa using hmu); nlinarith
      have hdiff : |K w - ybar n * mu w| ≤ 53000 := by
        calc
          |K w - ybar n * mu w| ≤ |K w| + |ybar n * mu w| := abs_sub _ _
          _ = K w + |ybar n| * |mu w| := by rw [abs_of_nonneg (K_nonneg w), abs_mul]
          _ ≤ 52488 + 1 * 324 := by nlinarith [abs_nonneg (mu w)]
          _ ≤ 53000 := by norm_num
      have hv := empV_ge_on_Tail2 (ybar n) (by linarith : 0 < t n) hγn hw
      have hexp : exp (-empV (t n) (γ n) (ybar n) w) ≤
          exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have h1 : t n * |K w - ybar n * mu w| ≤ 53000 * (t n + γ n) := by nlinarith
      have := mul_le_mul h1 hexp (exp_pos _).le (by positivity)
      linarith
    have hle := norm_setIntegral_le_of_norm_le_const (hfin2.lt_top) hbound
    rw [Real.norm_eq_abs] at hle
    have hconst_nn : 0 ≤ 53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) := by
      positivity
    calc
      |∫ w in Tail2, t n * (K w - ybar n * mu w) * exp (-empV (t n) (γ n) (ybar n) w)|
        ≤ 53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) * volume.real Tail2 := hle
      _ ≤ 53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n)) * 36 :=
          mul_le_mul_of_nonneg_left hvol hconst_nn
      _ = 36 * (53000 * (t n + γ n) * exp 1 * exp (-(1 / 65536 : ℝ) * (t n + γ n))) := by ring
  have hsq_le : √((t n + γ n) * γ n) ≤ t n + γ n := by
    calc
      √((t n + γ n) * γ n) ≤ √((t n + γ n) * (t n + γ n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      _ = t n + γ n := sqrt_mul_self (by linarith)
  have := mul_le_mul hsq_le hN_ub (abs_nonneg _) (by linarith)
  nlinarith

end

end MAIS.O69
