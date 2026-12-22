import MAIS.A8.StandardFamily
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exact Initialization Law for MAIS-O83

Formalizes Step 2 of the MAIS-O83 resolution using the exact independent Gaussian
initialization `a_j ~ N(0, σ²)`, `u_j ~ N(0, σ² I₃)` on `Params m`:
- Proves `μ {θ₀ | f_{θ₀}(x*) = 0} = 2⁻ᵐ` (all-dead event plus measure-zero hyperplane off it).
- Proves by exact sign symmetry `a ↦ -a` that `μ {θ₀ | f_{θ₀}(x*) < 0} = (1 - 2⁻ᵐ) / 2 = 1/2 - 2⁻⁽ᵐ⁺¹⁾`.
- Proves `μ {θ₀ | f_{θ₀}(x*) ≤ 0} = 1/2 + 2⁻⁽ᵐ⁺¹⁾`.
-/

namespace MAIS.O83

open MeasureTheory ProbabilityTheory MAIS.A8
open scoped ENNReal

noncomputable section

/-- Variance parameter `σ²` as a nonnegative real number. -/
def gaussVar (σ : ℝ) : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩

lemma gaussVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussVar σ ≠ 0 := by
  intro h
  have h1 : σ ^ 2 = 0 := congrArg NNReal.toReal h
  have h2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  linarith

/-- The 1D centered Gaussian `N(0, σ²)` with `σ > 0` assigns measure 0 to every singleton. -/
lemma gaussianReal_singleton_zero {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    gaussianReal 0 (gaussVar σ) {c} = 0 :=
  gaussianReal_absolutelyContinuous 0 (gaussVar_ne_zero hσ) Real.volume_singleton

/-- Independent Gaussian measure `N(0, σ²)` on `ι → ℝ`. -/
def piGaussian (ι : Type*) [Fintype ι] (σ : ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 (gaussVar σ))

instance piGaussian_isProbabilityMeasure (ι : Type*) [Fintype ι] (σ : ℝ) :
    IsProbabilityMeasure (piGaussian ι σ) := by
  unfold piGaussian
  infer_instance

/-- Output-weight initialization `a_j ~ N(0, σ²)` independently for `j : Fin m`. -/
def initMeasureA (m : ℕ) (σ : ℝ) : Measure (Fin m → ℝ) :=
  piGaussian (Fin m) σ

/-- Single hidden-neuron weight initialization `u_j ~ N(0, σ² I₃)`. -/
def initMeasureU1 (σ : ℝ) : Measure (Fin 3 → ℝ) :=
  piGaussian (Fin 3) σ

/-- Hidden-weight initialization `u_j ~ N(0, σ² I₃)` independently for `j : Fin m`. -/
def initMeasureU (m : ℕ) (σ : ℝ) : Measure (Fin m → Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin m => initMeasureU1 σ)

/-- Full independent Gaussian initialization `θ₀ = (a, u)` on `Params m`. -/
def initMeasure (m : ℕ) (σ : ℝ) : Measure (Params m) :=
  (initMeasureA m σ).prod (initMeasureU m σ)

instance initMeasureA_isProb (m : ℕ) (σ : ℝ) : IsProbabilityMeasure (initMeasureA m σ) :=
  piGaussian_isProbabilityMeasure (Fin m) σ

instance initMeasureU1_isProb (σ : ℝ) : IsProbabilityMeasure (initMeasureU1 σ) :=
  piGaussian_isProbabilityMeasure (Fin 3) σ

instance initMeasureU_isProb (m : ℕ) (σ : ℝ) : IsProbabilityMeasure (initMeasureU m σ) := by
  unfold initMeasureU
  infer_instance

instance initMeasure_isProb (m : ℕ) (σ : ℝ) : IsProbabilityMeasure (initMeasure m σ) := by
  unfold initMeasure
  infer_instance

/-- Sign-flip symmetry of `piGaussian ι σ`: `f ↦ -f` preserves the measure. -/
lemma piGaussian_map_neg (ι : Type*) [Fintype ι] (σ : ℝ) :
    (piGaussian ι σ).map (fun f : ι → ℝ => -f) = piGaussian ι σ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have hpre : (fun f : ι → ℝ => -f) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun x : ℝ => -x) ⁻¹' s i) := by
    ext f
    simp
  rw [hpre, piGaussian, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := gaussVar σ)
  simp only [neg_zero] at hmap
  have h1 := congrArg (fun m : Measure ℝ => m (s i)) hmap
  rw [Measure.map_apply measurable_neg (hs i)] at h1
  exact h1

/-- Any nontrivial affine hyperplane `{f | ∑ i, f i * w i = c}` on `Fin (n + 1) → ℝ`
has measure 0 under `piGaussian (Fin (n + 1)) σ`. -/
lemma piGaussian_fin_hyperplane_zero {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (w : Fin (n + 1) → ℝ) (j₀ : Fin (n + 1)) (hw : w j₀ ≠ 0) (c : ℝ) :
    piGaussian (Fin (n + 1)) σ {f : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), f i * w i = c} = 0 := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀
  have hmp : MeasurePreserving e (piGaussian (Fin (n + 1)) σ)
      ((gaussianReal 0 (gaussVar σ)).prod (piGaussian (Fin n) σ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 (gaussVar σ)) j₀
  let S : Set (Fin (n + 1) → ℝ) := {f | ∑ i : Fin (n + 1), f i * w i = c}
  let T : Set (ℝ × (Fin n → ℝ)) :=
    {q | q.1 * w j₀ + ∑ j : Fin n, q.2 j * w (j₀.succAbove j) = c}
  have hS_eq : S = e ⁻¹' T := by
    ext f
    simp only [S, T, Set.mem_preimage, Set.mem_ofPred_eq, e,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succAbove _ j₀]
    rfl
  have hT_meas : MeasurableSet T := by
    refine measurableSet_eq_fun ?_ measurable_const
    exact (measurable_fst.mul measurable_const).add
      (Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).mul measurable_const)
  change piGaussian (Fin (n + 1)) σ S = 0
  rw [hS_eq, hmp.measure_preimage hT_meas.nullMeasurableSet]
  rw [Measure.prod_apply_symm hT_meas]
  have hzero : ∀ y : Fin n → ℝ,
      gaussianReal 0 (gaussVar σ) ((fun x => (x, y)) ⁻¹' T) = 0 := by
    intro y
    have hslice : ((fun x => (x, y)) ⁻¹' T) =
        {(c - ∑ j : Fin n, y j * w (j₀.succAbove j)) / w j₀} := by
      ext x
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        rw [eq_div_iff hw]
        linarith
      · intro hx
        rw [hx, div_mul_cancel₀ _ hw]
        ring
    rw [hslice]
    exact gaussianReal_singleton_zero hσ _
  simp [hzero]

/-- For a single neuron `u ~ N(0, σ² I₃)`, `u · x* = 0` has probability 0. -/
lemma initMeasureU1_dot_xStar_eq_zero (L : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasureU1 σ {u : Fin 3 → ℝ | dot3 u (xStar L) = 0} = 0 := by
  have hx0 : xStar L 0 ≠ 0 := by
    simp [xStar, xAbs]
  exact piGaussian_fin_hyperplane_zero hσ (xStar L) 0 hx0 0

/-- For a single neuron `u ~ N(0, σ² I₃)`, `P(u · x* ≤ 0) = 1/2`. -/
lemma initMeasureU1_dot_xStar_nonpos (L : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasureU1 σ {u : Fin 3 → ℝ | dot3 u (xStar L) ≤ 0} = (2 : ℝ≥0∞)⁻¹ := by
  let Sneg : Set (Fin 3 → ℝ) := {u | dot3 u (xStar L) < 0}
  let Spos : Set (Fin 3 → ℝ) := {u | 0 < dot3 u (xStar L)}
  let Szero : Set (Fin 3 → ℝ) := {u | dot3 u (xStar L) = 0}
  have hdot_meas : Measurable (fun u : Fin 3 → ℝ => dot3 u (xStar L)) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).mul measurable_const
  have hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const hdot_meas
  have hSzero_meas : MeasurableSet Szero := measurableSet_eq_fun hdot_meas measurable_const
  have hsymm : initMeasureU1 σ Sneg = initMeasureU1 σ Spos := by
    have hmap := congrArg (fun m : Measure (Fin 3 → ℝ) => m Spos) (piGaussian_map_neg (Fin 3) σ)
    rw [Measure.map_apply measurable_neg hSpos_meas] at hmap
    have hpre : (fun u : Fin 3 → ℝ => -u) ⁻¹' Spos = Sneg := by
      ext u
      simp only [Spos, Sneg, Set.mem_preimage, Set.mem_ofPred_eq]
      have : dot3 (-u) (xStar L) = -dot3 u (xStar L) := dot3_neg_left u (xStar L)
      rw [this]
      constructor <;> intro h <;> linarith
    rw [hpre] at hmap
    exact hmap
  have hzero : initMeasureU1 σ Szero = 0 := initMeasureU1_dot_xStar_eq_zero L hσ
  have hunion : Sneg ∪ Szero = {u : Fin 3 → ℝ | dot3 u (xStar L) ≤ 0} := by
    ext u
    simp only [Sneg, Szero, Set.mem_union, Set.mem_ofPred_eq, le_iff_lt_or_eq]
  have hdisj1 : Disjoint Sneg Szero := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact ne_of_lt h1 h2
  have hle_eq : initMeasureU1 σ {u | dot3 u (xStar L) ≤ 0} = initMeasureU1 σ Sneg := by
    rw [← hunion, measure_union hdisj1 hSzero_meas, hzero, add_zero]
  have huniv : (Sneg ∪ Szero) ∪ Spos = Set.univ := by
    ext u
    simp only [hunion, Spos, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt _ _
  have hdisj2 : Disjoint (Sneg ∪ Szero) Spos := by
    rw [hunion, Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_ofPred_eq, Spos] at h1 h2
    exact not_lt_of_ge h1 h2
  have hsum : initMeasureU1 σ Sneg + initMeasureU1 σ Sneg = 1 := by
    have h1 : initMeasureU1 σ ((Sneg ∪ Szero) ∪ Spos) = 1 := by
      rw [huniv, measure_univ]
    rw [measure_union hdisj2 hSpos_meas, hunion, hle_eq, ← hsymm] at h1
    exact h1
  have h2 : (2 : ℝ≥0∞) * initMeasureU1 σ Sneg = 1 := by
    rw [two_mul]
    exact hsum
  rw [hle_eq]
  calc
    initMeasureU1 σ Sneg = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * initMeasureU1 σ Sneg) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = (2 : ℝ≥0∞)⁻¹ := mul_one _

/-- The all-dead event `D = {u | ∀ j, u_j · x* ≤ 0}` has probability `2⁻ᵐ`. -/
lemma initMeasureU_all_dead (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasureU m σ {u : Fin m → Fin 3 → ℝ | ∀ j : Fin m, dot3 (u j) (xStar L) ≤ 0} =
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  have hset : {u : Fin m → Fin 3 → ℝ | ∀ j : Fin m, dot3 (u j) (xStar L) ≤ 0} =
      Set.univ.pi (fun _ : Fin m => {v : Fin 3 → ℝ | dot3 v (xStar L) ≤ 0}) := by
    ext u
    simp
  rw [hset, initMeasureU, Measure.pi_pi]
  simp [initMeasureU1_dot_xStar_nonpos L hσ]

lemma measurable_evalNet (m : ℕ) (x : Fin 3 → ℝ) :
    Measurable (fun θ : Params m => evalNet θ x) := by
  unfold evalNet
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  have ha : Measurable (fun θ : Params m => θ.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hu : Measurable (fun θ : Params m => dot3 (θ.2 j) x) := by
    unfold dot3
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hcoord : Measurable (fun θ : Params m => θ.2 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
    exact hcoord.mul measurable_const
  exact ha.mul (hu.max measurable_const)

/-- Exact zero-logit probability at initialization: `P(f_{θ₀}(x*) = 0) = 2⁻ᵐ`. -/
theorem initMeasure_probe_zero_eq (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasure m σ {θ : Params m | evalNet θ (xStar L) = 0} = (2 : ℝ≥0∞)⁻¹ ^ m := by
  let Z : Set (Params m) := {θ | evalNet θ (xStar L) = 0}
  let D : Set (Fin m → Fin 3 → ℝ) := {u | ∀ j : Fin m, dot3 (u j) (xStar L) ≤ 0}
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun (measurable_evalNet m (xStar L)) measurable_const
  have hD_meas : MeasurableSet D := by
    have hset : D = Set.univ.pi (fun _ : Fin m => {v : Fin 3 → ℝ | dot3 v (xStar L) ≤ 0}) := by
      ext u; simp [D]
    rw [hset]
    refine MeasurableSet.univ_pi fun _ => ?_
    exact measurableSet_le
      (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).mul measurable_const)
      measurable_const
  rw [initMeasure, Measure.prod_apply_symm hZ_meas]
  have hslice : ∀ u : Fin m → Fin 3 → ℝ,
      initMeasureA m σ ((fun a => (a, u)) ⁻¹' Z) = Set.indicator D 1 u := by
    intro u
    by_cases hu : u ∈ D
    · rw [Set.indicator_of_mem hu]
      have huniv : ((fun a => (a, u)) ⁻¹' Z) = Set.univ := by
        ext a
        simp only [Z, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        unfold evalNet
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [relu_of_nonpos (hu j), mul_zero]
      rw [huniv, measure_univ]
      rfl
    · rw [Set.indicator_of_notMem hu]
      have hex : ∃ j₀ : Fin m, 0 < dot3 (u j₀) (xStar L) := by
        by_contra h
        push Not at h
        exact hu h
      rcases hex with ⟨j₀, hj₀⟩
      cases m with
      | zero => exact Fin.elim0 j₀
      | succ n =>
        have hw : relu (dot3 (u j₀) (xStar L)) ≠ 0 := by
          rw [relu_of_pos hj₀]
          exact ne_of_gt hj₀
        exact piGaussian_fin_hyperplane_zero hσ (fun j => relu (dot3 (u j) (xStar L))) j₀ hw 0
  simp_rw [hslice]
  rw [lintegral_indicator_one hD_meas]
  exact initMeasureU_all_dead L m hσ

/-- Sign symmetry at initialization: `P(f_{θ₀}(x*) < 0) = P(f_{θ₀}(x*) > 0)`. -/
lemma initMeasure_probe_neg_eq_pos (L m : ℕ) (σ : ℝ) :
    initMeasure m σ {θ : Params m | evalNet θ (xStar L) < 0} =
      initMeasure m σ {θ : Params m | 0 < evalNet θ (xStar L)} := by
  let T : Params m → Params m := Prod.map (fun a => -a) id
  have hT_meas : Measurable T := measurable_neg.prodMap measurable_id
  have hmap : (initMeasure m σ).map T = initMeasure m σ := by
    unfold initMeasure initMeasureA
    rw [← Measure.map_prod_map (piGaussian (Fin m) σ) (initMeasureU m σ) measurable_neg measurable_id,
      piGaussian_map_neg (Fin m) σ, Measure.map_id]
  have hpos_meas : MeasurableSet {θ : Params m | 0 < evalNet θ (xStar L)} :=
    measurableSet_lt measurable_const (measurable_evalNet m (xStar L))
  have h := congrArg (fun μ : Measure (Params m) => μ {θ : Params m | 0 < evalNet θ (xStar L)}) hmap
  rw [Measure.map_apply hT_meas hpos_meas] at h
  have hpre : T ⁻¹' {θ : Params m | 0 < evalNet θ (xStar L)} =
      {θ : Params m | evalNet θ (xStar L) < 0} := by
    ext ⟨a, u⟩
    simp only [T, Prod.map_apply, id_eq, Set.mem_preimage, Set.mem_ofPred_eq, evalNet_neg_a]
    constructor <;> intro hlt <;> linarith
  rw [hpre] at h
  exact h

/-- Exact initialization probability in `ℝ≥0∞`: `P(f_{θ₀}(x*) < 0) = (1 - 2⁻ᵐ) / 2`. -/
theorem initMeasure_probe_neg_eq (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    initMeasure m σ {θ : Params m | evalNet θ (xStar L) < 0} =
      (1 - (2 : ℝ≥0∞)⁻¹ ^ m) / 2 := by
  let Sneg : Set (Params m) := {θ | evalNet θ (xStar L) < 0}
  let Szero : Set (Params m) := {θ | evalNet θ (xStar L) = 0}
  let Spos : Set (Params m) := {θ | 0 < evalNet θ (xStar L)}
  have hzero_m : MeasurableSet Szero := measurableSet_eq_fun (measurable_evalNet m (xStar L)) measurable_const
  have hpos_m : MeasurableSet Spos := measurableSet_lt measurable_const (measurable_evalNet m (xStar L))
  have hdisj1 : Disjoint Sneg Szero := by
    rw [Set.disjoint_left]; intro θ h1 h2; exact ne_of_lt h1 h2
  have hdisj2 : Disjoint (Sneg ∪ Szero) Spos := by
    rw [Set.disjoint_left]; intro θ h1 h2
    simp only [Spos, Set.mem_ofPred_eq] at h2
    rcases h1 with h1 | h1
    · simp only [Sneg, Set.mem_ofPred_eq] at h1
      exact not_lt_of_gt h2 h1
    · simp only [Szero, Set.mem_ofPred_eq] at h1
      exact ne_of_gt h2 h1
  have huniv : (Sneg ∪ Szero) ∪ Spos = Set.univ := by
    ext θ
    simp only [Sneg, Szero, Spos, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (evalNet θ (xStar L)) 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum : initMeasure m σ Sneg + initMeasure m σ Szero + initMeasure m σ Spos = 1 := by
    have h1 : initMeasure m σ ((Sneg ∪ Szero) ∪ Spos) = 1 := by rw [huniv, measure_univ]
    rw [measure_union hdisj2 hpos_m, measure_union hdisj1 hzero_m] at h1
    exact h1
  rw [initMeasure_probe_neg_eq_pos L m σ] at hsum
  have h2 : (2 : ℝ≥0∞) * initMeasure m σ Spos + (2 : ℝ≥0∞)⁻¹ ^ m = 1 := by
    rw [initMeasure_probe_zero_eq L m hσ] at hsum
    rw [two_mul]
    simpa [add_assoc, add_comm, add_left_comm] using hsum
  have hfin : (2 : ℝ≥0∞)⁻¹ ^ m ≠ ⊤ := by
    exact ENNReal.pow_ne_top (by norm_num)
  have hsub : (2 : ℝ≥0∞) * initMeasure m σ Spos = 1 - (2 : ℝ≥0∞)⁻¹ ^ m := by
    rw [← h2, ENNReal.add_sub_cancel_right hfin]
  rw [initMeasure_probe_neg_eq_pos L m σ, ENNReal.div_eq_inv_mul]
  calc
    initMeasure m σ Spos = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * initMeasure m σ Spos) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * (1 - (2 : ℝ≥0∞)⁻¹ ^ m) := by rw [hsub]

/-- Real-valued exact initialization probability: `P(f_{θ₀}(x*) < 0) = 1/2 - 2⁻⁽ᵐ⁺¹⁾`. -/
theorem initMeasure_probe_neg_toReal (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (initMeasure m σ {θ : Params m | evalNet θ (xStar L) < 0}).toReal =
      1 / 2 - (2 : ℝ)⁻¹ ^ (m + 1) := by
  rw [initMeasure_probe_neg_eq L m hσ]
  have hle : (2 : ℝ≥0∞)⁻¹ ^ m ≤ 1 := by
    calc
      (2 : ℝ≥0∞)⁻¹ ^ m ≤ (1 : ℝ≥0∞) ^ m := by
        gcongr
        norm_num
      _ = 1 := one_pow m
  rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le hle (by norm_num),
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [pow_succ]
  ring

/-- Real-valued exact nonpositive probability at initialization: `P(f_{θ₀}(x*) ≤ 0) = 1/2 + 2⁻⁽ᵐ⁺¹⁾`. -/
theorem initMeasure_probe_nonpos_toReal (L m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (initMeasure m σ {θ : Params m | evalNet θ (xStar L) ≤ 0}).toReal =
      1 / 2 + (2 : ℝ)⁻¹ ^ (m + 1) := by
  let Sneg : Set (Params m) := {θ | evalNet θ (xStar L) < 0}
  let Szero : Set (Params m) := {θ | evalNet θ (xStar L) = 0}
  have hunion : Sneg ∪ Szero = {θ : Params m | evalNet θ (xStar L) ≤ 0} := by
    ext θ; simp [Sneg, Szero, le_iff_lt_or_eq]
  have hdisj : Disjoint Sneg Szero := by
    rw [Set.disjoint_left]; intro θ h1 h2; exact ne_of_lt h1 h2
  have hzero_m : MeasurableSet Szero :=
    measurableSet_eq_fun (measurable_evalNet m (xStar L)) measurable_const
  rw [← hunion, measure_union hdisj hzero_m, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [initMeasure_probe_neg_toReal L m hσ, initMeasure_probe_zero_eq L m hσ]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_succ]
  ring

end

end MAIS.O83
