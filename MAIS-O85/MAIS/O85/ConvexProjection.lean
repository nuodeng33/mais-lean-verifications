import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# MAIS-O85: Convex-Hull Projection Criterion for Max-Margin Misgeneralization

Core Hilbert-space convex-projection and hard-margin SVM characterization
formalizing Theorem 1 of the MAIS-O85 candidate solution
(`Math-for-AI-Safety/MAIS`, Issue #13, MAIS-A8 Problem 5.9).

## Attribution
- Original problem: MAIS-O85 / MAIS-A8 Problem 5.9
  (`https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O85.md`)
- Candidate solution: OpenAI Codex & Svyatoslav Novikov (`@kumino`),
  GitHub Issue #13 (CC BY 4.0).
-/

namespace MAIS.O85

open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex hull of a finite family of training features `z : Fin L → E`. -/
def trainHull {L : ℕ} (z : Fin L → E) : Set E :=
  convexHull ℝ (Set.range z)

/-- A finite training feature family is strictly linearly separable if some linear
functional `w` is strictly positive on every training feature `z p`. -/
def IsSeparable {L : ℕ} (z : Fin L → E) : Prop :=
  ∃ w : E, ∀ p : Fin L, 0 < ⟪w, z p⟫

/-- Hard-margin feasibility: `w · z p ≥ 1` for every training example `p`. -/
def IsFeasible {L : ℕ} (z : Fin L → E) (w : E) : Prop :=
  ∀ p : Fin L, 1 ≤ ⟪w, z p⟫

/-- Hard-margin SVM solution: `w` is feasible and minimizes `(1/2) ‖w‖²` among
all feasible vectors. -/
def IsHardMargin {L : ℕ} (z : Fin L → E) (w : E) : Prop :=
  IsFeasible z w ∧ ∀ u : E, IsFeasible z u → (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- `c₀` is the Euclidean projection of the origin onto `C`: `c₀ ∈ C` and `c₀`
minimizes the norm on `C`. -/
def IsOriginProj (C : Set E) (c₀ : E) : Prop :=
  c₀ ∈ C ∧ ∀ x ∈ C, ‖c₀‖ ≤ ‖x‖

/-- Probability simplex on `Fin L`. -/
def IsProbSimplex {L : ℕ} (lam : Fin L → ℝ) : Prop :=
  (∀ p : Fin L, 0 ≤ lam p) ∧ ∑ p : Fin L, lam p = 1

/-! ### Basic geometric properties of `trainHull` -/

lemma trainHull_convex {L : ℕ} (z : Fin L → E) : Convex ℝ (trainHull z) :=
  convex_convexHull ℝ (Set.range z)

lemma trainHull_nonempty {L : ℕ} (hL : 0 < L) (z : Fin L → E) : (trainHull z).Nonempty := by
  refine ⟨z ⟨0, hL⟩, subset_convexHull ℝ (Set.range z) ⟨⟨0, hL⟩, rfl⟩⟩

lemma trainHull_isCompact {L : ℕ} (z : Fin L → E) : IsCompact (trainHull z) :=
  (Set.finite_range z).isCompact_convexHull ℝ

lemma trainHull_isComplete {L : ℕ} (z : Fin L → E) : IsComplete (trainHull z) :=
  (trainHull_isCompact z).isComplete

lemma mem_trainHull_of_index {L : ℕ} (z : Fin L → E) (p : Fin L) : z p ∈ trainHull z :=
  subset_convexHull ℝ (Set.range z) ⟨p, rfl⟩

/-- Explicit convex-combination characterization of `trainHull z` indexed by `Fin L`. -/
lemma mem_trainHull_iff_exists_simplex {L : ℕ} (z : Fin L → E) (x : E) :
    x ∈ trainHull z ↔ ∃ lam : Fin L → ℝ, IsProbSimplex lam ∧ ∑ p : Fin L, lam p • z p = x := by
  constructor
  · intro hx
    classical
    have hrange : Set.range z = (Finset.univ.image z : Set E) := by
      ext y; simp
    rw [trainHull, hrange, Finset.convexHull_eq] at hx
    rcases hx with ⟨w, hw0, hw1, hcm⟩
    choose inv hinv using fun y (hy : y ∈ Finset.univ.image z) =>
      Finset.mem_image.mp hy
    let lam : Fin L → ℝ := fun p =>
      ∑ y ∈ Finset.univ.image z, if h : y ∈ Finset.univ.image z then
        if inv y h = p then w y else 0
      else 0
    refine ⟨lam, ⟨?_, ?_⟩, ?_⟩
    · intro p
      refine Finset.sum_nonneg fun y hy => ?_
      simp only [hy, ↓reduceDIte]
      split_ifs
      · exact hw0 y hy
      · exact le_rfl
    · calc
        ∑ p : Fin L, lam p
            = ∑ y ∈ Finset.univ.image z, ∑ p : Fin L,
                (if h : y ∈ Finset.univ.image z then if inv y h = p then w y else 0 else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ y ∈ Finset.univ.image z, w y := by
              refine Finset.sum_congr rfl fun y hy => ?_
              simp [hy]
        _ = 1 := hw1
    · calc
        ∑ p : Fin L, lam p • z p
            = ∑ p : Fin L, ∑ y ∈ Finset.univ.image z,
                (if h : y ∈ Finset.univ.image z then if inv y h = p then w y else 0 else 0) • z p := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_smul]
        _ = ∑ y ∈ Finset.univ.image z, ∑ p : Fin L,
                (if h : y ∈ Finset.univ.image z then if inv y h = p then w y else 0 else 0) • z p := by
              rw [Finset.sum_comm]
        _ = ∑ y ∈ Finset.univ.image z, w y • y := by
              refine Finset.sum_congr rfl fun y hy => ?_
              simp only [hy, ↓reduceDIte, ite_smul, zero_smul, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
              rw [(hinv y hy).2]
        _ = (Finset.univ.image z).centerMass w id := by
              rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
              rfl
        _ = x := hcm
  · rintro ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact (trainHull_convex z).sum_mem (fun p _ => h0 p) h1 (fun p _ => mem_trainHull_of_index z p)

/-! ### Origin projection: existence, uniqueness, and variational inequality -/

omit [InnerProductSpace ℝ E] in
/-- Equivalence between `IsOriginProj C c₀` and `‖0 - c₀‖ = ⨅ w : C, ‖0 - w‖`. -/
lemma isOriginProj_iff_norm_eq_iInf {C : Set E} {c₀ : E} (hc₀ : c₀ ∈ C) :
    IsOriginProj C c₀ ↔ ‖(0 : E) - c₀‖ = ⨅ w : C, ‖(0 : E) - (w : E)‖ := by
  have hne : Nonempty C := ⟨⟨c₀, hc₀⟩⟩
  have hbdd : BddBelow (Set.range fun w : C => ‖(0 : E) - (w : E)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨_, hmin⟩
    apply le_antisymm
    · refine le_ciInf fun w => ?_
      simpa using hmin w.1 w.2
    · exact ciInf_le hbdd ⟨c₀, hc₀⟩
  · intro heq
    refine ⟨hc₀, fun x hx => ?_⟩
    have hle : ⨅ w : C, ‖(0 : E) - (w : E)‖ ≤ ‖(0 : E) - x‖ := ciInf_le hbdd ⟨x, hx⟩
    rw [← heq] at hle
    simpa using hle

/-- Variational inequality for Euclidean projection of the origin onto a convex set (Eq. (3)):
`IsOriginProj C c₀ ↔ ∀ z ∈ C, ‖c₀‖² ≤ ⟪c₀, z⟫`. -/
theorem originProj_variational_iff {C : Set E} (hC : Convex ℝ C) {c₀ : E} (hc₀ : c₀ ∈ C) :
    IsOriginProj C c₀ ↔ ∀ z ∈ C, ‖c₀‖ ^ 2 ≤ ⟪c₀, z⟫ := by
  rw [isOriginProj_iff_norm_eq_iInf hc₀, norm_eq_iInf_iff_real_inner_le_zero hC hc₀]
  constructor
  · intro h z hz
    have h1 := h z hz
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
    linarith
  · intro h z hz
    have h1 := h z hz
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith

/-- Uniqueness of the origin projection onto any convex set. -/
theorem originProj_unique {C : Set E} (hC : Convex ℝ C) {c₁ c₂ : E}
    (h1 : IsOriginProj C c₁) (h2 : IsOriginProj C c₂) : c₁ = c₂ := by
  have hv1 := (originProj_variational_iff hC h1.1).mp h1 c₂ h2.1
  have hv2 := (originProj_variational_iff hC h2.1).mp h2 c₁ h1.1
  rw [real_inner_comm c₁ c₂] at hv2
  have hnorm_sq : ‖c₁ - c₂‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    linarith
  have hzero : ‖c₁ - c₂‖ = 0 := by nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Existence and uniqueness of the origin projection `c₀ = P_C(0)` onto `trainHull z`. -/
theorem existsUnique_originProj {L : ℕ} (hL : 0 < L) (z : Fin L → E) :
    ∃! c₀ : E, IsOriginProj (trainHull z) c₀ := by
  obtain ⟨c₀, hc₀, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (trainHull_nonempty hL z) (trainHull_isComplete z) (trainHull_convex z) (0 : E)
  have hproj : IsOriginProj (trainHull z) c₀ :=
    (isOriginProj_iff_norm_eq_iInf hc₀).mpr hmin
  exact ⟨c₀, hproj, fun c' hc' => originProj_unique (trainHull_convex z) hc' hproj⟩

/-- Quadratic-program equivalence: `c₀` is the origin projection onto `trainHull z`
iff `c₀` attains the minimum squared norm over the probability simplex. -/
theorem originProj_iff_simplex_min {L : ℕ} (z : Fin L → E) (c₀ : E) :
    IsOriginProj (trainHull z) c₀ ↔
      (∃ lam : Fin L → ℝ, IsProbSimplex lam ∧ ∑ p : Fin L, lam p • z p = c₀) ∧
      ∀ lam : Fin L → ℝ, IsProbSimplex lam → ‖c₀‖ ^ 2 ≤ ‖∑ p : Fin L, lam p • z p‖ ^ 2 := by
  constructor
  · rintro ⟨hc₀, hmin⟩
    refine ⟨(mem_trainHull_iff_exists_simplex z c₀).mp hc₀, fun lam hlam => ?_⟩
    have hx : ∑ p : Fin L, lam p • z p ∈ trainHull z :=
      (mem_trainHull_iff_exists_simplex z _).mpr ⟨lam, hlam, rfl⟩
    have hle := hmin _ hx
    nlinarith [norm_nonneg c₀, norm_nonneg (∑ p : Fin L, lam p • z p)]
  · rintro ⟨⟨lam₀, hlam₀, rfl⟩, hmin⟩
    refine ⟨(mem_trainHull_iff_exists_simplex z _).mpr ⟨lam₀, hlam₀, rfl⟩, fun x hx => ?_⟩
    rcases (mem_trainHull_iff_exists_simplex z x).mp hx with ⟨lam, hlam, rfl⟩
    have hsq := hmin lam hlam
    nlinarith [norm_nonneg (∑ p : Fin L, lam₀ p • z p), norm_nonneg (∑ p : Fin L, lam p • z p)]

/-! ### Separability equivalence and Hard-Margin SVM characterization -/

/-- A linear functional `w` is strictly positive on every `z p` iff it is strictly
positive on the entire convex hull `trainHull z`. -/
lemma inner_pos_on_trainHull_iff {L : ℕ} (z : Fin L → E) (w : E) :
    (∀ p : Fin L, 0 < ⟪w, z p⟫) ↔ ∀ x ∈ trainHull z, 0 < ⟪w, x⟫ := by
  constructor
  · intro hw x hx
    rcases (mem_trainHull_iff_exists_simplex z x).mp hx with ⟨lam, ⟨h0, h1⟩, rfl⟩
    rw [inner_sum]
    have hpos_exists : ∃ p : Fin L, 0 < lam p := by
      by_contra h
      push Not at h
      have hsum : ∑ p : Fin L, lam p ≤ 0 := Finset.sum_nonpos fun p _ => h p
      linarith
    obtain ⟨p₀, hp₀⟩ := hpos_exists
    have hterm_pos : 0 < ⟪w, lam p₀ • z p₀⟫ := by
      rw [inner_smul_right]
      exact mul_pos hp₀ (hw p₀)
    have hterm_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin L)), 0 ≤ ⟪w, lam p • z p⟫ := by
      intro p _
      rw [inner_smul_right]
      exact mul_nonneg (h0 p) (le_of_lt (hw p))
    exact Finset.sum_pos' hterm_nonneg ⟨p₀, Finset.mem_univ p₀, hterm_pos⟩
  · intro h p
    exact h (z p) (mem_trainHull_of_index z p)

/-- Separability is equivalent to `0 ∉ trainHull z`. -/
theorem isSeparable_iff_zero_not_mem {L : ℕ} (hL : 0 < L) (z : Fin L → E) :
    IsSeparable z ↔ (0 : E) ∉ trainHull z := by
  constructor
  · rintro ⟨w, hw⟩ h0
    have hpos := (inner_pos_on_trainHull_iff z w).mp hw 0 h0
    rw [inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  · intro h0
    obtain ⟨c₀, hproj, _⟩ := existsUnique_originProj hL z
    have hne : c₀ ≠ 0 := fun heq => h0 (heq ▸ hproj.1)
    have hvar := (originProj_variational_iff (trainHull_convex z) hproj.1).mp hproj
    refine ⟨c₀, fun p => ?_⟩
    have hnorm_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact lt_of_lt_of_le hnorm_pos (hvar (z p) (mem_trainHull_of_index z p))

/-- Separability is equivalent to `c₀ ≠ 0` for the origin projection `c₀ = P_C(0)`. -/
theorem isSeparable_iff_originProj_ne_zero {L : ℕ} (hL : 0 < L) (z : Fin L → E)
    {c₀ : E} (hproj : IsOriginProj (trainHull z) c₀) :
    IsSeparable z ↔ c₀ ≠ 0 := by
  rw [isSeparable_iff_zero_not_mem hL z]
  constructor
  · intro h0 heq
    exact h0 (heq ▸ hproj.1)
  · intro hne h0
    have hle : ‖c₀‖ ≤ ‖(0 : E)‖ := hproj.2 0 h0
    rw [norm_zero] at hle
    exact hne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg c₀)))

/-- Every feasible vector satisfies `1 ≤ ⟪w, c₀⟫` for any `c₀ ∈ trainHull z`. -/
lemma one_le_inner_of_feasible {L : ℕ} {z : Fin L → E} {w c₀ : E}
    (hw : IsFeasible z w) (hc₀ : c₀ ∈ trainHull z) : 1 ≤ ⟪w, c₀⟫ := by
  rcases (mem_trainHull_iff_exists_simplex z c₀).mp hc₀ with ⟨lam, ⟨h0, h1⟩, rfl⟩
  rw [inner_sum]
  calc
    (1 : ℝ) = ∑ p : Fin L, lam p := h1.symm
    _ = ∑ p : Fin L, lam p * 1 := by simp
    _ ≤ ∑ p : Fin L, lam p * ⟪w, z p⟫ := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hw p) (h0 p)
    _ = ∑ p : Fin L, ⟪w, lam p • z p⟫ := by
          refine Finset.sum_congr rfl fun p _ => (inner_smul_right w (z p) (lam p)).symm

/-- Explicit hard-margin vector `wHat = c₀ / ‖c₀‖²` is the unique hard-margin SVM solution
whenever `c₀ = P_C(0) ≠ 0` (Eq. (1)). -/
theorem hardMargin_unique_eq {L : ℕ} (z : Fin L → E) {c₀ : E}
    (hproj : IsOriginProj (trainHull z) c₀) (hne : c₀ ≠ 0) :
    IsHardMargin z ((‖c₀‖ ^ 2)⁻¹ • c₀) ∧
      ∀ w : E, IsHardMargin z w → w = (‖c₀‖ ^ 2)⁻¹ • c₀ := by
  set wHat : E := (‖c₀‖ ^ 2)⁻¹ • c₀
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hne
  have hsq_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos hc₀_pos
  have hvar := (originProj_variational_iff (trainHull_convex z) hproj.1).mp hproj
  have hwHat_feas : IsFeasible z wHat := by
    intro p
    show 1 ≤ ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, z p⟫
    rw [inner_smul_left, RCLike.conj_to_real]
    have hle := hvar (z p) (mem_trainHull_of_index z p)
    rw [inv_mul_eq_div, one_le_div hsq_pos]
    exact hle
  have hwHat_norm_sq : ‖wHat‖ ^ 2 = (‖c₀‖ ^ 2)⁻¹ := by
    show ‖(‖c₀‖ ^ 2)⁻¹ • c₀‖ ^ 2 = (‖c₀‖ ^ 2)⁻¹
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsq_pos)), mul_pow, inv_pow]
    field_simp [ne_of_gt hsq_pos]
  have hw_lower : ∀ u : E, IsFeasible z u → (‖c₀‖ ^ 2)⁻¹ ≤ ‖u‖ ^ 2 := by
    intro u hu
    have h1 : 1 ≤ ⟪u, c₀⟫ := one_le_inner_of_feasible hu hproj.1
    have hcs : ⟪u, c₀⟫ ≤ ‖u‖ * ‖c₀‖ := real_inner_le_norm u c₀
    have hprod : 1 ≤ ‖u‖ * ‖c₀‖ := le_trans h1 hcs
    have hsq : 1 ≤ (‖u‖ * ‖c₀‖) ^ 2 := by nlinarith
    rw [mul_pow] at hsq
    rw [inv_le_iff_one_le_mul₀' hsq_pos]
    linarith
  have hwHat_hm : IsHardMargin z wHat := by
    refine ⟨hwHat_feas, fun u hu => ?_⟩
    rw [hwHat_norm_sq]
    linarith [hw_lower u hu]
  refine ⟨hwHat_hm, fun w hw => ?_⟩
  have hw_norm_sq : ‖w‖ ^ 2 = (‖c₀‖ ^ 2)⁻¹ := by
    have hle1 : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wHat‖ ^ 2 := hw.2 wHat hwHat_hm.1
    rw [hwHat_norm_sq] at hle1
    have hle2 : (‖c₀‖ ^ 2)⁻¹ ≤ ‖w‖ ^ 2 := hw_lower w hw.1
    linarith
  have h1 : 1 ≤ ⟪w, c₀⟫ := one_le_inner_of_feasible hw.1 hproj.1
  have hdiff_sq : ‖w - wHat‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hw_norm_sq, hwHat_norm_sq]
    have hinner : ⟪w, wHat⟫ = (‖c₀‖ ^ 2)⁻¹ * ⟪w, c₀⟫ := by
      show ⟪w, (‖c₀‖ ^ 2)⁻¹ • c₀⟫ = (‖c₀‖ ^ 2)⁻¹ * ⟪w, c₀⟫
      rw [inner_smul_right]
    rw [hinner]
    have hmul : (‖c₀‖ ^ 2)⁻¹ ≤ (‖c₀‖ ^ 2)⁻¹ * ⟪w, c₀⟫ := by
      simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hsq_pos))
    linarith
  have hzero : ‖w - wHat‖ = 0 := by nlinarith [norm_nonneg (w - wHat)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Exact probe-score identity: `⟪wHat, zStar⟫ = ⟪c₀, zStar⟫ / ‖c₀‖²`. -/
lemma hardMargin_inner_probe_eq (c₀ zStar : E) :
    ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ = ⟪c₀, zStar⟫ / ‖c₀‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div]

/-- Sign equivalence at the probe feature (Eq. (2)):
`SignType.sign ⟪wHat, zStar⟫ = SignType.sign ⟪c₀, zStar⟫`, together with
the three-way trichotomy equivalences (`>`, `<`, `=`). -/
theorem sign_hardMargin_probe_eq {c₀ : E} (hne : c₀ ≠ 0) (zStar : E) :
    (0 < ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ ↔ 0 < ⟪c₀, zStar⟫) ∧
    (⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ < 0 ↔ ⟪c₀, zStar⟫ < 0) ∧
    (⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ = 0 ↔ ⟪c₀, zStar⟫ = 0) ∧
    SignType.sign ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ = SignType.sign ⟪c₀, zStar⟫ := by
  have hsq : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [hardMargin_inner_probe_eq]
  have hpos : 0 < ⟪c₀, zStar⟫ / ‖c₀‖ ^ 2 ↔ 0 < ⟪c₀, zStar⟫ := div_pos_iff_of_pos_right hsq
  have hneg : ⟪c₀, zStar⟫ / ‖c₀‖ ^ 2 < 0 ↔ ⟪c₀, zStar⟫ < 0 := div_neg_iff.trans (by
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact h1
    · intro h1
      exact Or.inr ⟨h1, hsq⟩)
  have hzero : ⟪c₀, zStar⟫ / ‖c₀‖ ^ 2 = 0 ↔ ⟪c₀, zStar⟫ = 0 :=
    div_eq_zero_iff.trans (or_iff_left (ne_of_gt hsq))
  refine ⟨hpos, hneg, hzero, ?_⟩
  rcases lt_trichotomy ⟪c₀, zStar⟫ 0 with hlt | heq | hgt
  · rw [sign_neg hlt, sign_neg (hneg.mpr hlt)]
  · rw [heq, zero_div, sign_zero]
  · rw [sign_pos hgt, sign_pos (hpos.mpr hgt)]

/-- **Theorem 1 (Convex-hull projection criterion)** of MAIS-O85:
For any finite training feature family `z : Fin L → E` (`L > 0`) and probe `zStar : E`:
1. There exists a unique Euclidean projection `c₀ = P_C(0)` onto `C = conv{z₀, ..., z_{L-1}}`.
2. `z` is strictly linearly separable iff `0 ∉ C` iff `c₀ ≠ 0`.
3. Whenever `z` is separable, `wHat = c₀ / ‖c₀‖²` is the unique hard-margin solution and
   `sign ⟪wHat, zStar⟫ = sign ⟪c₀, zStar⟫`. -/
theorem theorem_1_convex_hull_projection_criterion {L : ℕ} (hL : 0 < L)
    (z : Fin L → E) (zStar : E) :
    ∃! c₀ : E, IsOriginProj (trainHull z) c₀ ∧
      (IsSeparable z ↔ (0 : E) ∉ trainHull z) ∧
      (IsSeparable z ↔ c₀ ≠ 0) ∧
      (IsSeparable z →
        (IsHardMargin z ((‖c₀‖ ^ 2)⁻¹ • c₀) ∧
          ∀ w : E, IsHardMargin z w → w = (‖c₀‖ ^ 2)⁻¹ • c₀) ∧
        SignType.sign ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ = SignType.sign ⟪c₀, zStar⟫) := by
  obtain ⟨c₀, hproj, huniq⟩ := existsUnique_originProj hL z
  refine ⟨c₀, ⟨hproj, isSeparable_iff_zero_not_mem hL z,
    isSeparable_iff_originProj_ne_zero hL z hproj, fun hsep => ?_⟩, ?_⟩
  · have hne : c₀ ≠ 0 := (isSeparable_iff_originProj_ne_zero hL z hproj).mp hsep
    exact ⟨hardMargin_unique_eq z hproj hne, (sign_hardMargin_probe_eq hne zStar).2.2.2⟩
  · intro c' hc'
    exact huniq c' hc'.1

end MAIS.O85
