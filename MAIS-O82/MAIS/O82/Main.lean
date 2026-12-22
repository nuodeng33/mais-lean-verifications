import MAIS.A8.Monotonicity
import MAIS.O83.InitLaw
import MAIS.O82.Residual
import MAIS.O82.Anchored
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# MAIS-O82 Main Theorems: Theorem 2, Conjecture 5.2, and Remark 6

Formalizes the complete proof of MAIS-O82 (`Math-for-AI-Safety/MAIS#26`, `o82-note.pdf`,
submitted by `26david26` / David Holmes; argument by GPT-5.6 Sol, verification/write-up
by Anthropic Claude, licensed under CC BY 4.0),
resolving Conjecture 5.2 of MAIS-A8 ("One neuron is enough: wide networks walk away from
the coin with probability one") for every `L ≥ 4` (in fact every `L ≥ 1`), `σ > 0`, and
every learning rate `η > 0` (with no smallness condition on `η`):

- `o82_probe_sign_flips_at_most_once` (Remark 6): along every trajectory, once the probe
  logit becomes strictly positive it remains strictly positive forever.
- `o82_prob_monotone` & `o82_prob_tendsto_iSup` (Theorem 2(i)):
  `q(k) := P(f_{θ_k}(x*) > 0)` is nondecreasing in `k`, hence converges to `⨆ k, q(k)`.
- `initMeasure_anchoredEvent_eq` (Step 4): under independent Gaussian initialization
  `a_j ~ N(0, σ²)`, `u_j ~ N(0, σ² I₃)`, the probability that at least one neuron is
  anchored is exactly `1 - (15 / 16)^m`.
- `o82_theorem2` (Theorem 2(i)-(ii)): `q(k)` converges to `q_∞ ≥ 1 - (15 / 16)^m`.
- `o82_conjecture_5_2` (Conjecture 1 / MAIS-A8 Conjecture 5.2):
  `lim_{m → ∞} liminf_{k → ∞} P(f_{θ_k}(x*) > 0) = 1` for every `L ≥ 4`, `σ > 0`, `η > 0`.
-/

namespace MAIS.O82

open MeasureTheory ProbabilityTheory Filter Topology MAIS.A8 MAIS.O83
open scoped ENNReal

noncomputable section

/-- The event that the probe logit is strictly positive after `k` gradient steps. -/
def posProbeEvent (L m : ℕ) (η : ℝ) (k : ℕ) : Set (Params m) :=
  {θ₀ : Params m | 0 < evalNet (trajectory L η θ₀ k) (xStar L)}

/-- The probability `q(k) := P(f_{θ_k}(x*) > 0)` under independent Gaussian initialization. -/
def posProbeProb (L m : ℕ) (σ η : ℝ) (k : ℕ) : ℝ :=
  (initMeasure m σ (posProbeEvent L m η k)).toReal

/-- Borel measurability of `reluDeriv` (`1_{z > 0}`). -/
private lemma measurable_reluDeriv : Measurable reluDeriv := by
  unfold reluDeriv
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- Borel measurability of `dot3` with a fixed vector `x`. -/
private lemma measurable_dot3_left (x : Fin 3 → ℝ) : Measurable (fun u : Fin 3 → ℝ => dot3 u x) := by
  unfold dot3
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const

/-- Borel measurability of `evalNet · x` on `Params m`. -/
private lemma measurable_evalNet_left (m : ℕ) (x : Fin 3 → ℝ) :
    Measurable (fun θ : Params m => evalNet θ x) := by
  unfold evalNet relu
  refine Finset.measurable_sum _ fun j _ => ?_
  have ha : Measurable (fun θ : Params m => θ.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hu : Measurable (fun θ : Params m => dot3 (θ.2 j) x) :=
    (measurable_dot3_left x).comp ((measurable_pi_apply j).comp measurable_snd)
  exact ha.mul (hu.max measurable_const)

/-- Borel measurability of `lambdaWeight L · p` on `Params m`. -/
private lemma measurable_lambdaWeight (L m : ℕ) (p : Fin L) :
    Measurable (fun θ : Params m => lambdaWeight L θ p) := by
  unfold lambdaWeight
  have hexp : Measurable (fun θ : Params m => Real.exp (evalNet θ (xTrain L p.1))) :=
    Real.continuous_exp.measurable.comp (measurable_evalNet_left m (xTrain L p.1))
  exact measurable_const.mul (measurable_const.add hexp).inv

/-- Borel measurability of one gradient descent step `gdStep L η` on `Params m`. -/
lemma measurable_gdStep (L m : ℕ) (η : ℝ) : Measurable (gdStep L η (m := m)) := by
  unfold gdStep
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval (fun j => ?_)
    have ha : Measurable (fun θ : Params m => θ.1 j) := (measurable_pi_apply j).comp measurable_fst
    have hA : Measurable (fun θ : Params m => A_coeff L θ j) := by
      unfold A_coeff relu
      refine Finset.measurable_sum _ fun p _ => ?_
      have hlam := measurable_lambdaWeight L m p
      have hu : Measurable (fun θ : Params m => dot3 (θ.2 j) (xTrain L p.1)) :=
        (measurable_dot3_left (xTrain L p.1)).comp ((measurable_pi_apply j).comp measurable_snd)
      exact hlam.mul (hu.max measurable_const)
    exact ha.add (measurable_const.mul hA)
  · refine Measurable.of_eval (fun j => Measurable.of_eval (fun i => ?_))
    have hui : Measurable (fun θ : Params m => θ.2 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
    have ha : Measurable (fun θ : Params m => θ.1 j) := (measurable_pi_apply j).comp measurable_fst
    have hB : Measurable (fun θ : Params m => B_vec L θ j i) := by
      unfold B_vec
      refine Finset.measurable_sum _ fun p _ => ?_
      have hlam := measurable_lambdaWeight L m p
      have hu : Measurable (fun θ : Params m => dot3 (θ.2 j) (xTrain L p.1)) :=
        (measurable_dot3_left (xTrain L p.1)).comp ((measurable_pi_apply j).comp measurable_snd)
      exact (hlam.mul (measurable_reluDeriv.comp hu)).mul measurable_const
    exact hui.add ((measurable_const.mul ha).mul hB)

/-- Borel measurability of the `k`-th GD iterate `θ₀ ↦ trajectory L η θ₀ k`. -/
lemma measurable_trajectory (L m : ℕ) (η : ℝ) (k : ℕ) :
    Measurable (fun θ₀ : Params m => trajectory L η θ₀ k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    have hcomp : Measurable (fun θ₀ : Params m => gdStep L η (trajectory L η θ₀ k)) :=
      (measurable_gdStep L m η).comp ih
    simpa [trajectory, Function.iterate_succ_apply'] using hcomp

/-- Every positive-probe event `posProbeEvent L m η k` is Borel measurable, certifying that
`posProbeProb L m σ η k` is a genuine probability (not merely an outer measure). -/
theorem measurableSet_posProbeEvent (L m : ℕ) (η : ℝ) (k : ℕ) :
    MeasurableSet (posProbeEvent L m η k) := by
  unfold posProbeEvent
  exact measurableSet_lt measurable_const
    ((measurable_evalNet_left m (xStar L)).comp (measurable_trajectory L m η k))

/-- The event that at least one hidden neuron starts in the strictly positive orthant. -/
def anchoredEvent (m : ℕ) : Set (Params m) :=
  {θ₀ : Params m | ∃ j : Fin m, isAnchored θ₀ j}

/-- Remark 6 (`o82-note.pdf`): along every trajectory, once the probe logit is strictly
positive, it stays strictly positive at every subsequent step (so its sign can flip from
`< 0` to `> 0` at most once). -/
theorem o82_probe_sign_flips_at_most_once {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (θ₀ : Params m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hpos : 0 < evalNet (trajectory L η θ₀ k₁) (xStar L)) :
    0 < evalNet (trajectory L η θ₀ k₂) (xStar L) :=
  lt_of_lt_of_le hpos (probe_logit_traj_mono hL hη θ₀ hk)

/-- The positive-probe events form a nondecreasing chain in `k`. -/
lemma posProbeEvent_mono {L : ℕ} (hL : 1 ≤ L) {m : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    Monotone (posProbeEvent L m η) := by
  intro k₁ k₂ hk θ₀ hθ
  exact o82_probe_sign_flips_at_most_once hL hη θ₀ hk hθ

/-- Theorem 2(i) (monotonicity): `q(k) = P(f_{θ_k}(x*) > 0)` is nondecreasing in `k`. -/
theorem o82_prob_monotone {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Monotone (posProbeProb L m σ η) := by
  intro k₁ k₂ hk
  unfold posProbeProb
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (posProbeEvent_mono hL hη hk))

lemma posProbeProb_le_one (L m : ℕ) (σ η : ℝ) (k : ℕ) :
    posProbeProb L m σ η k ≤ 1 := by
  unfold posProbeProb
  have hle : initMeasure m σ (posProbeEvent L m η k) ≤ 1 := prob_le_one
  simpa using ENNReal.toReal_mono (by norm_num) hle

lemma posProbeProb_nonneg (L m : ℕ) (σ η : ℝ) (k : ℕ) :
    0 ≤ posProbeProb L m σ η k :=
  ENNReal.toReal_nonneg

/-- Theorem 2(i) (convergence): `q(k)` converges as `k → ∞` to `⨆ k, q(k)`. -/
theorem o82_prob_tendsto_iSup {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (posProbeProb L m σ η) atTop (nhds (⨆ k, posProbeProb L m σ η k)) := by
  refine tendsto_atTop_ciSup (o82_prob_monotone hL m σ hη) ?_
  exact ⟨1, Set.forall_mem_range.mpr (posProbeProb_le_one L m σ η)⟩

/-- Consequently `liminf_{k → ∞} q(k) = ⨆ k, q(k)`. -/
lemma o82_prob_liminf_eq_iSup {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Filter.liminf (posProbeProb L m σ η) atTop = ⨆ k, posProbeProb L m σ η k :=
  (o82_prob_tendsto_iSup hL m σ hη).liminf_eq

/-! ### Step 4: Exact probability of the anchored event -/

/-- For a 1D centered Gaussian `N(0, σ²)` with `σ > 0`, `P(X > 0) = 1/2`. -/
lemma gaussianReal_Ioi_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have hsymm : gaussianReal 0 (gaussVar σ) (Set.Iio (0 : ℝ)) =
      gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) := by
    have hmap := congrArg (fun μ : Measure ℝ => μ (Set.Ioi (0 : ℝ)))
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := gaussVar σ))
    simp only [neg_zero] at hmap
    rw [Measure.map_apply measurable_neg measurableSet_Ioi] at hmap
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    rw [hpre] at hmap
    exact hmap
  have hzero : gaussianReal 0 (gaussVar σ) {(0 : ℝ)} = 0 := gaussianReal_singleton_zero hσ 0
  have hunion : Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} = Set.Iic (0 : ℝ) := by
    ext x; simp [le_iff_lt_or_eq]
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) {(0 : ℝ)} := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact ne_of_lt hx1 hx2
  have hIic : gaussianReal 0 (gaussVar σ) (Set.Iic (0 : ℝ)) =
      gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) := by
    rw [← hunion, measure_union hdisj1 (measurableSet_singleton 0), hzero, add_zero, hsymm]
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
  have hdisj2 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
  have hsum : gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) +
      gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) = 1 := by
    have h1 : gaussianReal 0 (gaussVar σ) (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = 1 := by
      rw [huniv, measure_univ]
    rw [measure_union hdisj2 measurableSet_Ioi, hIic] at h1
    exact h1
  have h2 : (2 : ℝ≥0∞) * gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) = 1 := by
    rw [two_mul]; exact hsum
  calc
    gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ))
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = (2 : ℝ≥0∞)⁻¹ := mul_one _

/-- For a 1D centered Gaussian `N(0, σ²)` with `σ > 0`, `P(X ≤ 0) = 1/2`. -/
lemma gaussianReal_Iic_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal 0 (gaussVar σ) (Set.Iic (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
  have h1 : gaussianReal 0 (gaussVar σ) (Set.Iic (0 : ℝ)) +
      gaussianReal 0 (gaussVar σ) (Set.Ioi (0 : ℝ)) = 1 := by
    rw [← measure_union hdisj measurableSet_Ioi, huniv, measure_univ]
  rw [gaussianReal_Ioi_zero hσ] at h1
  have hsub := congrArg (fun x : ℝ≥0∞ => x - (2 : ℝ≥0∞)⁻¹) h1
  rw [ENNReal.add_sub_cancel_right (by norm_num)] at hsub
  rw [hsub]
  have h12 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  conv_lhs => rw [h12]
  exact ENNReal.add_sub_cancel_right (by norm_num)

/-- Positive orthant probability for a single hidden neuron `u ~ N(0, σ² I₃)`:
`P(∀ i : Fin 3, 0 < u i) = (1/2)^3 = 1/8`. -/
lemma initMeasureU1_pos_orthant {σ : ℝ} (hσ : 0 < σ) :
    initMeasureU1 σ {u : Fin 3 → ℝ | ∀ i : Fin 3, 0 < u i} = (8 : ℝ≥0∞)⁻¹ := by
  have hset : {u : Fin 3 → ℝ | ∀ i : Fin 3, 0 < u i} =
      Set.univ.pi (fun _ : Fin 3 => Set.Ioi (0 : ℝ)) := by
    ext u; simp
  rw [hset, initMeasureU1, piGaussian, Measure.pi_pi]
  simp only [gaussianReal_Ioi_zero hσ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow]
  norm_num

/-- Product-measure expectation factorization for i.i.d. coordinates on `Fin m → α`:
`∫⁻ u, ∏ j, g (u j) ∂(Measure.pi fun _ => ν) = (∫⁻ v, g v ∂ν) ^ m`. -/
lemma lintegral_pi_prod_eq_pow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∀ m : ℕ,
      (∫⁻ u : Fin m → α, ∏ j : Fin m, g (u j) ∂(Measure.pi fun _ : Fin m => ν)) =
        (∫⁻ v : α, g v ∂ν) ^ m
  | 0 => by
    simp [measure_univ]
  | m + 1 => by
    let e : (Fin (m + 1) → α) ≃ᵐ α × (Fin m → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => ν)
        (ν.prod (Measure.pi fun _ : Fin m => ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
    let F : α × (Fin m → α) → ℝ≥0∞ := fun p => g p.1 * ∏ j : Fin m, g (p.2 j)
    have hF_meas : Measurable F :=
      (hg.comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun j _ =>
          hg.comp ((measurable_pi_apply j).comp measurable_snd))
    have hcomp : ∀ u : Fin (m + 1) → α, (∏ j : Fin (m + 1), g (u j)) = F (e u) := by
      intro u
      simp [F, e, Fin.prod_univ_succ, Fin.tail]
    simp_rw [hcomp]
    rw [hmp.lintegral_comp_emb e.measurableEmbedding F]
    rw [lintegral_prod F hF_meas.aemeasurable]
    simp only [F]
    have hmeas_prod : Measurable (fun y : Fin m → α => ∏ j : Fin m, g (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ => hg.comp (measurable_pi_apply j)
    have hinner : ∀ x : α,
        (∫⁻ y : Fin m → α, g x * ∏ j : Fin m, g (y j) ∂(Measure.pi fun _ : Fin m => ν)) =
          g x * (∫⁻ v : α, g v ∂ν) ^ m := by
      intro x
      rw [lintegral_const_mul _ hmeas_prod]
      rw [lintegral_pi_prod_eq_pow ν g hg m]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hg, pow_succ']

/-- Exact probability of having no anchored neuron: `P(∀ j, ¬ isAnchored θ₀ j) = (15 / 16)^m`. -/
lemma initMeasure_noAnchored_eq (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasure m σ (anchoredEvent m)ᶜ = ((15 : ℝ≥0∞) / 16) ^ m := by
  let P3 : Set (Fin 3 → ℝ) := {v : Fin 3 → ℝ | ∀ i : Fin 3, 0 < v i}
  have hP3_meas : MeasurableSet P3 := by
    have : P3 = Set.univ.pi (fun _ : Fin 3 => Set.Ioi (0 : ℝ)) := by ext v; simp [P3]
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hE_meas : MeasurableSet (anchoredEvent m) := by
    have : anchoredEvent m =
        ⋃ j : Fin m, ({θ : Params m | 0 < θ.1 j} ∩
          ⋂ i : Fin 3, {θ : Params m | 0 < θ.2 j i}) := by
      ext θ
      simp [anchoredEvent, isAnchored]
    rw [this]
    refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_fst)
    · exact measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))
  rw [initMeasure, Measure.prod_apply_symm hE_meas.compl]
  let g : (Fin 3 → ℝ) → ℝ≥0∞ := fun v => if v ∈ P3 then (2 : ℝ≥0∞)⁻¹ else 1
  have hg_meas : Measurable g :=
    Measurable.ite hP3_meas measurable_const measurable_const
  have hslice : ∀ u : Fin m → Fin 3 → ℝ,
      initMeasureA m σ ((fun a => (a, u)) ⁻¹' (anchoredEvent m)ᶜ) = ∏ j : Fin m, g (u j) := by
    intro u
    have hpre : (fun a : Fin m → ℝ => (a, u)) ⁻¹' (anchoredEvent m)ᶜ =
        Set.univ.pi (fun j : Fin m => if u j ∈ P3 then Set.Iic (0 : ℝ) else Set.univ) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_compl_iff, anchoredEvent, isAnchored, Set.mem_ofPred_eq,
        not_exists, not_and, Set.mem_univ_pi]
      refine forall_congr' fun j => ?_
      by_cases hu : u j ∈ P3
      · rw [ite_eq_left hu, Set.mem_Iic]
        have hu' : ∀ i : Fin 3, 0 < u j i := hu
        constructor
        · intro h
          by_contra hle
          have hgt : 0 < a j := lt_of_not_ge hle
          exact h hgt hu'
        · intro hle hgt _
          linarith
      · rw [ite_eq_right hu]
        simp only [Set.mem_univ, iff_true]
        intro _ h
        exact hu h
    rw [hpre, initMeasureA, piGaussian, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hu : u j ∈ P3
    · simp only [g, hu, ↓reduceIte, gaussianReal_Iic_zero hσ]
    · simp only [g, hu, ↓reduceIte, measure_univ]
  simp_rw [hslice]
  rw [initMeasureU, lintegral_pi_prod_eq_pow (initMeasureU1 σ) g hg_meas m]
  congr 1
  have hg_eq : ∀ v : Fin 3 → ℝ,
      g v = P3.indicator (fun _ => (2 : ℝ≥0∞)⁻¹) v + P3ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v := by
    intro v
    by_cases hv : v ∈ P3
    · simp [g, hv]
    · simp [g, hv]
  simp_rw [hg_eq]
  rw [lintegral_add_left (measurable_const.indicator hP3_meas)]
  rw [lintegral_indicator_const hP3_meas, lintegral_indicator_const hP3_meas.compl]
  rw [prob_compl_eq_one_sub hP3_meas, initMeasureU1_pos_orthant hσ]
  have h18 : (1 : ℝ≥0∞) - (8 : ℝ≥0∞)⁻¹ = 7 / 8 := by
    have h1 : (1 : ℝ≥0∞) = (7 : ℝ≥0∞) / 8 + (8 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, mul_comm (8 : ℝ≥0∞)⁻¹, ← add_one_mul]
      norm_num
      exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
    conv_lhs => rw [h1]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  rw [h18, one_mul]
  have h16 : (2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ + 7 / 8 = 15 / 16 := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h28 : (2 : ℝ≥0∞) * 8 = 16 := by norm_num
    rw [h28]
    have h78 : (7 : ℝ≥0∞) / 8 = 14 / 16 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      have h16_eq : (16 : ℝ≥0∞) = 2 * 8 := by norm_num
      rw [h16_eq, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      have h14 : (14 : ℝ≥0∞) = 2 * 7 := by norm_num
      rw [h14]
      calc
        (8 : ℝ≥0∞)⁻¹ * 7 = (8 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2 * 7) := by
          rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ = (2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ * (2 * 7) := by ring
    rw [h78, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc
      (16 : ℝ≥0∞)⁻¹ + (16 : ℝ≥0∞)⁻¹ * 14 = (16 : ℝ≥0∞)⁻¹ * 1 + (16 : ℝ≥0∞)⁻¹ * 14 := by
        rw [mul_one]
      _ = (16 : ℝ≥0∞)⁻¹ * (1 + 14) := by rw [← mul_add]
      _ = (16 : ℝ≥0∞)⁻¹ * 15 := by norm_num
  exact h16

/-- Exact probability of the anchored event in `ℝ≥0∞`:
`P(∃ j, isAnchored θ₀ j) = 1 - (15 / 16)^m`. -/
theorem initMeasure_anchoredEvent_eq (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasure m σ (anchoredEvent m) = 1 - ((15 : ℝ≥0∞) / 16) ^ m := by
  have hE_meas : MeasurableSet (anchoredEvent m) := by
    have : anchoredEvent m =
        ⋃ j : Fin m, ({θ : Params m | 0 < θ.1 j} ∩
          ⋂ i : Fin 3, {θ : Params m | 0 < θ.2 j i}) := by
      ext θ; simp [anchoredEvent, isAnchored]
    rw [this]
    refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_fst)
    · exact measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))
  have hsum : initMeasure m σ (anchoredEvent m) + initMeasure m σ (anchoredEvent m)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hE_meas.compl, Set.union_compl_self, measure_univ]
  rw [initMeasure_noAnchored_eq m hσ] at hsum
  have hfin : ((15 : ℝ≥0∞) / 16) ^ m ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [← hsum, ENNReal.add_sub_cancel_right hfin]

/-- Exact probability of the anchored event in `ℝ`:
`P(∃ j, isAnchored θ₀ j) = 1 - (15 / 16)^m`. -/
theorem initMeasure_anchoredEvent_toReal (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (initMeasure m σ (anchoredEvent m)).toReal = 1 - (15 / 16 : ℝ) ^ m := by
  rw [initMeasure_anchoredEvent_eq m hσ]
  have hle : ((15 : ℝ≥0∞) / 16) ^ m ≤ 1 := by
    calc
      ((15 : ℝ≥0∞) / 16) ^ m ≤ (1 : ℝ≥0∞) ^ m := by
        gcongr
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        norm_num
      _ = 1 := one_pow m
  rw [ENNReal.toReal_sub_of_le hle (by norm_num), ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_div]
  norm_num

/-- **Theorem 2 (`o82-note.pdf`)**: For every `L ≥ 1` (in particular `L ≥ 4`), every width `m`,
every `σ > 0`, and every learning rate `η > 0`:
(i) `q(k) := P(f_{θ_k}(x*) > 0)` is nondecreasing in `k` and converges as `k → ∞` to `q_∞`;
(ii) `q_∞ ≥ 1 - (15 / 16)^m`. -/
theorem o82_theorem2 {L : ℕ} (hL : 1 ≤ L) (m : ℕ) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    Monotone (posProbeProb L m σ η) ∧
    ∃ q : ℝ, Tendsto (posProbeProb L m σ η) atTop (nhds q) ∧
      1 - (15 / 16 : ℝ) ^ m ≤ q := by
  have hη0 : 0 ≤ η := le_of_lt hη
  refine ⟨o82_prob_monotone hL m σ hη0, ⨆ k, posProbeProb L m σ η k,
    o82_prob_tendsto_iSup hL m σ hη0, ?_⟩
  have hsub : anchoredEvent m ⊆ ⋃ k : ℕ, posProbeEvent L m η k := by
    intro θ₀ ⟨j, hj⟩
    rcases anchored_eventually_pos hL hη hj with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hmeas_le : initMeasure m σ (anchoredEvent m) ≤
      ⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k) := by
    calc
      initMeasure m σ (anchoredEvent m)
        ≤ initMeasure m σ (⋃ k : ℕ, posProbeEvent L m η k) := measure_mono hsub
      _ = ⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k) :=
          (posProbeEvent_mono hL hη0).measure_iUnion
  have htop : (⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k)) ≠ ⊤ := by
    have hle1 : (⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k)) ≤ 1 :=
      iSup_le fun _ => prob_le_one
    exact ne_top_of_le_ne_top (by norm_num) hle1
  have htoReal : (initMeasure m σ (anchoredEvent m)).toReal ≤
      (⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k)).toReal :=
    ENNReal.toReal_mono htop hmeas_le
  have hiSup_eq : (⨆ k : ℕ, initMeasure m σ (posProbeEvent L m η k)).toReal =
      ⨆ k : ℕ, posProbeProb L m σ η k := by
    have hbdd : BddAbove (Set.range (posProbeProb L m σ η)) :=
      ⟨1, Set.forall_mem_range.mpr (posProbeProb_le_one L m σ η)⟩
    apply le_antisymm
    · refine ENNReal.toReal_le_of_le_ofReal
        (le_ciSup_of_le hbdd 0 (posProbeProb_nonneg L m σ η 0)) ?_
      refine iSup_le fun k => ?_
      have hk_le : posProbeProb L m σ η k ≤ ⨆ n, posProbeProb L m σ η n := le_ciSup hbdd k
      calc
        initMeasure m σ (posProbeEvent L m η k)
          = ENNReal.ofReal (posProbeProb L m σ η k) := by
            rw [posProbeProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (⨆ n, posProbeProb L m σ η n) := ENNReal.ofReal_le_ofReal hk_le
    · refine ciSup_le fun k => ?_
      exact ENNReal.toReal_mono htop (le_iSup (fun n => initMeasure m σ (posProbeEvent L m η n)) k)
  rw [initMeasure_anchoredEvent_toReal m hσ, hiSup_eq] at htoReal
  exact htoReal

/-- Quantitative lower bound on `liminf_{k → ∞} P(f_{θ_k}(x*) > 0)` for every `L ≥ 1`, `m`,
`σ > 0`, and `η > 0`. -/
theorem o82_liminf_lower_bound {L : ℕ} (hL : 1 ≤ L) (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {η : ℝ} (hη : 0 < η) :
    1 - (15 / 16 : ℝ) ^ m ≤ Filter.liminf (posProbeProb L m σ η) atTop := by
  rcases (o82_theorem2 hL m hσ hη).2 with ⟨q, hq, hbound⟩
  rw [hq.liminf_eq]
  exact hbound

/-- **MAIS-O82 / MAIS-A8 Conjecture 5.2 (Resolution)**:
For every integer `L ≥ 4`, every initialization scale `σ > 0`, and every learning rate `η > 0`
(with no smallness condition on `η`):
`lim_{m → ∞} liminf_{k → ∞} P(f_{θ_k}(x*) > 0) = 1`. -/
theorem o82_conjecture_5_2 {L : ℕ} (hL : 4 ≤ L) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m : ℕ => Filter.liminf (posProbeProb L m σ η) atTop) atTop (nhds 1) := by
  have hL1 : 1 ≤ L := by omega
  have hη0 : 0 ≤ η := le_of_lt hη
  have hlower : Tendsto (fun m : ℕ => 1 - (15 / 16 : ℝ) ^ m) atTop (nhds 1) := by
    have hpow : Tendsto (fun m : ℕ => (15 / 16 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro m
    exact o82_liminf_lower_bound hL1 m hσ hη
  · intro m
    dsimp only
    rw [o82_prob_liminf_eq_iSup hL1 m σ hη0]
    exact ciSup_le (posProbeProb_le_one L m σ η)

end

end MAIS.O82

