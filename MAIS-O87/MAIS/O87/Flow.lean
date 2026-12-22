import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import MAIS.O87.Gradient

/-!
# MAIS-O87: Gradient Flow Existence, Monotone Combinations, and Lemma 1

This module formalizes Sections 3 and 4 of Robert Sneiderman's paper
*"A negative solution to MAIS-O87"* (September 2026):
- Global existence, uniqueness, and continuous dependence on initial data of the
  gradient flow `ẇ = ∇J(w)` via Picard–Lindelöf and Grönwall (`exists_gradFlow`,
  `gradFlow_continuous_init`),
- Section 3 monotone combinations `A = d - b`, `R = A - a`, `S = A + a`:
  - `A'(t) > 0` everywhere, `|w'_j| ≤ L A'`, hence `A(t) → +∞` (Eq. 5),
  - Barbalat's lemma: `∇J(w(t)) → 0` and `κ_{p,c}(w(t)) → 0` (Eq. 6),
  - `R'(t) ≥ 0 ⇒ R(t) ≥ R(0)` (Eq. 7) and `S'(t) ≥ 0 ⇒ S(t) ≥ S(0)` (Eq. 8),
- Section 4 (Lemma 1): every adjacent logit `ℓ_c = z_{c-1, c}` (`1 ≤ c ≤ L`) and
  `q_c = z_{c+1, c}` (`1 ≤ c < L`) tends to either `+∞` or `-∞` as `t → +∞`.
-/

namespace MAIS.O87

open scoped BigOperators
open Filter Topology Set Metric

noncomputable section

/-! ### Gradient flow definition, uniqueness, continuous dependence, and global existence -/

/-- A global `C¹` trajectory `w : ℝ → W` satisfies the MAIS-O87 gradient flow ODE `ẇ = ∇J(w)`. -/
def IsGradFlow (L : ℕ) (ε : ℝ) (w : ℝ → W) : Prop :=
  ∀ t : ℝ, ∀ j : Fin 3, HasDerivAt (fun u => w u j) (gradJ L ε (w t) j) t

lemma IsGradFlow.hasDerivAt_pi {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) (t : ℝ) :
    HasDerivAt w (gradJ L ε (w t)) t :=
  _root_.hasDerivAt_pi.mpr (hw t)

lemma IsGradFlow.continuous {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) :
    Continuous w :=
  continuous_iff_continuousAt.mpr fun t => (hw.hasDerivAt_pi t).continuousAt

lemma IsGradFlow.continuous_coord {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) (j : Fin 3) :
    Continuous (fun t => w t j) :=
  continuous_iff_continuousAt.mpr fun t => (hw t j).continuousAt

/-- Continuous dependence / Grönwall bound for two gradient flow solutions on `t ≥ 0`. -/
theorem gradFlow_dist_le_nonneg {L : ℕ} {ε : ℝ} {K : NNReal}
    (hK : LipschitzWith K (gradJ L ε))
    {w₁ w₂ : ℝ → W} (hw₁ : IsGradFlow L ε w₁) (hw₂ : IsGradFlow L ε w₂)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (w₁ t) (w₂ t) ≤ dist (w₁ 0) (w₂ 0) * Real.exp ((K : ℝ) * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => gradJ L ε) (a := 0) (b := t)
    (fun _ => hK)
    hw₁.continuous.continuousOn (fun u _ => (hw₁.hasDerivAt_pi u).hasDerivWithinAt)
    hw₂.continuous.continuousOn (fun u _ => (hw₂.hasDerivAt_pi u).hasDerivWithinAt)
    (le_refl (dist (w₁ 0) (w₂ 0))) t ⟨ht, le_refl t⟩
  simpa [sub_zero] using h

/-- Uniqueness of gradient flow solutions on `ℝ`. -/
theorem gradFlow_unique {L : ℕ} {ε : ℝ} {w₁ w₂ : ℝ → W}
    (hw₁ : IsGradFlow L ε w₁) (hw₂ : IsGradFlow L ε w₂) (h0 : w₁ 0 = w₂ 0) :
    w₁ = w₂ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  ext t j
  have hdist : dist (w₁ t) (w₂ t) = 0 := by
    by_cases ht : 0 ≤ t
    · have hle := gradFlow_dist_le_nonneg hK hw₁ hw₂ ht
      rw [h0, dist_self, zero_mul] at hle
      exact le_antisymm hle dist_nonneg
    · have ht' : 0 ≤ -t := by linarith
      let v₁ : ℝ → W := fun u => w₁ (-u)
      let v₂ : ℝ → W := fun u => w₂ (-u)
      have hv₁ : ∀ u ∈ Ico (0 : ℝ) (-t), HasDerivWithinAt v₁ (-gradJ L ε (v₁ u)) (Ici u) u := by
        intro u _
        have hcomp : HasDerivAt v₁ (-gradJ L ε (v₁ u)) u := by
          rw [hasDerivAt_pi]; intro i
          have hc := (hw₁ (-u) i).comp u (hasDerivAt_neg u)
          simpa [v₁, Function.comp_def] using hc
        exact hcomp.hasDerivWithinAt
      have hv₂ : ∀ u ∈ Ico (0 : ℝ) (-t), HasDerivWithinAt v₂ (-gradJ L ε (v₂ u)) (Ici u) u := by
        intro u _
        have hcomp : HasDerivAt v₂ (-gradJ L ε (v₂ u)) u := by
          rw [hasDerivAt_pi]; intro i
          have hc := (hw₂ (-u) i).comp u (hasDerivAt_neg u)
          simpa [v₂, Function.comp_def] using hc
        exact hcomp.hasDerivWithinAt
      have hKneg : LipschitzWith K (fun x : W => -gradJ L ε x) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [dist_neg_neg]
        exact hK.dist_le_mul x y
      have hle := dist_le_of_trajectories_ODE (v := fun _ x => -gradJ L ε x) (a := 0) (b := -t)
        (fun _ => hKneg)
        (hw₁.continuous.comp continuous_neg).continuousOn hv₁
        (hw₂.continuous.comp continuous_neg).continuousOn hv₂
        (le_refl (dist (v₁ 0) (v₂ 0))) (-t) ⟨ht', le_refl (-t)⟩
      simp only [v₁, v₂, Function.comp_apply, neg_neg, neg_zero, h0, dist_self, zero_mul, sub_zero] at hle
      exact le_antisymm hle dist_nonneg
  exact congrFun (dist_eq_zero.mp hdist) j

/-- Local solution on `[-T, T]` via Picard–Lindelöf. -/
lemma exists_gradFlow_on_Icc {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w₀ : W) (T : ℝ) (hT : 0 < T) :
    ∃ α : ℝ → W, Continuous α ∧ α 0 = w₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (gradJ L ε (α t)) (Icc (-T) T) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  let M : NNReal := Real.toNNReal (((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ))
  have hM_val : (M : ℝ) = ((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hnorm_le : ∀ x : W, ‖gradJ L ε x‖ ≤ (M : ℝ) := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg M)]
    intro j
    rw [Real.norm_eq_abs, hM_val]
    exact abs_gradJ_le hL hε0 hε1 x j
  let a : NNReal := M * Real.toNNReal T + 1
  have ht0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun (_ : ℝ) (x : W) => gradJ L ε x)
      ⟨0, ht0⟩ w₀ a 0 M K := by
    refine IsPicardLindelof.of_time_independent
      (fun x _ => hnorm_le x) hK.lipschitzOnWith ?_
    have hmax : max (T - 0) (0 - -T) = T := by simp
    rw [hmax]
    simp only [a, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_zero,
      sub_zero, Real.coe_toNNReal T (le_of_lt hT)]
    linarith
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self (le_refl 0))
  let γ := ODE.FunSpace.next hPL (mem_closedBall_self (le_refl 0)) β
  let α : ℝ → W := γ.compProj
  have hα_cont : Continuous α := γ.continuous.comp continuous_projIcc
  have hα0 : α 0 = w₀ := by
    change γ.compProj 0 = w₀
    rw [ODE.FunSpace.compProj_apply, Set.projIcc_of_mem _ ht0]
    exact ODE.FunSpace.next_apply₀ hPL (mem_closedBall_self (le_refl 0)) β
  have hα_pic : ∀ t ∈ Icc (-T) T,
      α t = ODE.picard (fun (_ : ℝ) (x : W) => gradJ L ε x) 0 w₀ α t := by
    intro t ht
    change γ.compProj t = _
    rw [ODE.FunSpace.compProj_apply, Set.projIcc_of_mem _ ht]
    have heq : γ = β := hβ
    have hnext := ODE.FunSpace.next_apply hPL (mem_closedBall_self (le_refl 0)) β (t := ⟨t, ht⟩)
    simpa [α, γ, heq] using hnext
  refine ⟨α, hα_cont, hα0, fun t ht => ?_⟩
  have hcont_f : ContinuousOn (Function.uncurry (fun (_ : ℝ) (x : W) => gradJ L ε x))
      ((Icc (-T) T) ×ˢ univ) :=
    (hK.continuous.comp continuous_snd).continuousOn
  have hderiv := ODE.hasDerivWithinAt_picard_Icc ht0 hcont_f hα_cont.continuousOn
    (fun _ _ => mem_univ _) w₀ ht
  exact hderiv.congr (fun s hs => hα_pic s hs) (hα_pic t ht)

/-- Uniqueness of two solutions on `[-T, T]` agreeing at `0`. -/
lemma gradFlow_on_Icc_unique {L : ℕ} {ε : ℝ} {T : ℝ} (hT : 0 < T)
    {α₁ α₂ : ℝ → W} (hc₁ : Continuous α₁) (hc₂ : Continuous α₂)
    (h0 : α₁ 0 = α₂ 0)
    (hd₁ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt α₁ (gradJ L ε (α₁ t)) (Icc (-T) T) t)
    (hd₂ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt α₂ (gradJ L ε (α₂ t)) (Icc (-T) T) t) :
    ∀ t ∈ Icc (-T) T, α₁ t = α₂ t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  intro t ht
  by_cases hsign : 0 ≤ t
  · have hle := dist_le_of_trajectories_ODE (v := fun _ => gradJ L ε) (a := 0) (b := T)
      (fun _ => hK)
      hc₁.continuousOn
      (fun u hu => (hd₁ u ⟨by linarith [hu.1], le_of_lt hu.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [hu.1], hu.2⟩))
      hc₂.continuousOn
      (fun u hu => (hd₂ u ⟨by linarith [hu.1], le_of_lt hu.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [hu.1], hu.2⟩))
      (le_refl (dist (α₁ 0) (α₂ 0))) t ⟨hsign, ht.2⟩
    rw [h0, dist_self, zero_mul] at hle
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  · let v₁ : ℝ → W := fun u => α₁ (-u)
    let v₂ : ℝ → W := fun u => α₂ (-u)
    have hKneg : LipschitzWith K (fun x : W => -gradJ L ε x) :=
      LipschitzWith.of_dist_le_mul fun x y => by rw [dist_neg_neg]; exact hK.dist_le_mul x y
    have hv₁ : ∀ u ∈ Ico (0 : ℝ) T, HasDerivWithinAt v₁ (-gradJ L ε (v₁ u)) (Ici u) u := by
      intro u hu
      have hneg_mem : -u ∈ Icc (-T) T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hnhds : Icc (-T) T ∈ 𝓝[Iic (-u)] (-u) :=
        Icc_mem_nhdsLE_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd_le : HasDerivWithinAt α₁ (gradJ L ε (α₁ (-u))) (Iic (-u)) (-u) :=
        (hd₁ (-u) hneg_mem).mono_of_mem_nhdsWithin hnhds
      have hmaps : MapsTo Neg.neg (Ici u) (Iic (-u)) := fun x hx => by
        show -x ≤ -u; linarith [show u ≤ x from hx]
      rw [hasDerivWithinAt_pi]; intro i
      have hd_i := (hasDerivWithinAt_pi.mp hd_le) i
      have hcomp := hd_i.comp u (hasDerivAt_neg u).hasDerivWithinAt hmaps
      simpa [v₁, Function.comp_def] using hcomp
    have hv₂ : ∀ u ∈ Ico (0 : ℝ) T, HasDerivWithinAt v₂ (-gradJ L ε (v₂ u)) (Ici u) u := by
      intro u hu
      have hneg_mem : -u ∈ Icc (-T) T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hnhds : Icc (-T) T ∈ 𝓝[Iic (-u)] (-u) :=
        Icc_mem_nhdsLE_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd_le : HasDerivWithinAt α₂ (gradJ L ε (α₂ (-u))) (Iic (-u)) (-u) :=
        (hd₂ (-u) hneg_mem).mono_of_mem_nhdsWithin hnhds
      have hmaps : MapsTo Neg.neg (Ici u) (Iic (-u)) := fun x hx => by
        show -x ≤ -u; linarith [show u ≤ x from hx]
      rw [hasDerivWithinAt_pi]; intro i
      have hd_i := (hasDerivWithinAt_pi.mp hd_le) i
      have hcomp := hd_i.comp u (hasDerivAt_neg u).hasDerivWithinAt hmaps
      simpa [v₂, Function.comp_def] using hcomp
    have hle := dist_le_of_trajectories_ODE (v := fun _ x => -gradJ L ε x) (a := 0) (b := T)
      (fun _ => hKneg)
      (hc₁.comp continuous_neg).continuousOn hv₁
      (hc₂.comp continuous_neg).continuousOn hv₂
      (le_refl (dist (v₁ 0) (v₂ 0))) (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [v₁, v₂, Function.comp_apply, neg_neg, neg_zero, h0, dist_self, zero_mul] at hle
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- Global existence of the MAIS-O87 gradient flow from every finite initialization `w₀ : W`. -/
theorem exists_gradFlow {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w₀ : W) :
    ∃ w : ℝ → W, w 0 = w₀ ∧ IsGradFlow L ε w := by
  have hex : ∀ n : ℕ, ∃ α : ℝ → W, Continuous α ∧ α 0 = w₀ ∧
      ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivWithinAt α (gradJ L ε (α t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t :=
    fun n => exists_gradFlow_on_Icc hL hε0 hε1 w₀ ((n : ℝ) + 1) (by positivity)
  choose α hα_cont hα0 hα_deriv using hex
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), α m t = α n t := by
    intro m n hmn t ht
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hsub : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact gradFlow_on_Icc_unique (by positivity) (hα_cont m) (hα_cont n)
      (by rw [hα0 m, hα0 n]) (hα_deriv m) (fun u hu => (hα_deriv n u (hsub hu)).mono hsub) t ht
  let w : ℝ → W := fun t => α (Nat.ceil |t|) t
  have hw_eq : ∀ (n : ℕ) (t : ℝ), |t| ≤ (n : ℝ) + 1 → w t = α n t := by
    intro n t ht
    let k := Nat.ceil |t|
    have hk_bound : |t| ≤ (k : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    have ht_k : t ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := abs_le.mp hk_bound
    have ht_n : t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := abs_le.mp ht
    rcases le_total k n with hkn | hnk
    · exact hagree k n hkn t ht_k
    · exact (hagree n k hnk t ht_n).symm
  refine ⟨w, ?_, ?_⟩
  · have h0 : |(0 : ℝ)| ≤ (0 : ℝ) + 1 := by norm_num
    rw [hw_eq 0 0 h0, hα0 0]
  · intro t
    let n : ℕ := Nat.ceil |t| + 1
    have hlt : |t| < (n : ℝ) + 1 := by
      have h1 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      simp only [n, Nat.cast_add, Nat.cast_one]
      linarith
    have ht_mem : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := abs_lt.mp hlt
    have hnhds : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∈ 𝓝 t :=
      Icc_mem_nhds ht_mem.1 ht_mem.2
    have hderiv_n : HasDerivAt (α n) (gradJ L ε (α n t)) t :=
      (hα_deriv n t (Ioo_subset_Icc_self ht_mem)).hasDerivAt hnhds
    have hev : w =ᶠ[𝓝 t] α n := by
      filter_upwards [hnhds] with s hs
      exact hw_eq n s (abs_le.mpr hs)
    have hderiv_w : HasDerivAt w (gradJ L ε (w t)) t := by
      rw [hw_eq n t (le_of_lt hlt)]
      exact hderiv_n.congr_of_eventuallyEq hev
    exact (hasDerivAt_pi.mp hderiv_w)

/-- Canonical global gradient flow `gradFlow L ε hL hε0 hε1 w₀ t` starting from `w₀`. -/
def gradFlow {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w₀ : W) : ℝ → W :=
  Classical.choose (exists_gradFlow hL hε0 hε1 w₀)

lemma gradFlow_zero {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w₀ : W) :
    gradFlow hL hε0 hε1 w₀ 0 = w₀ :=
  (Classical.choose_spec (exists_gradFlow hL hε0 hε1 w₀)).1

lemma gradFlow_isGradFlow {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w₀ : W) :
    IsGradFlow L ε (gradFlow hL hε0 hε1 w₀) :=
  (Classical.choose_spec (exists_gradFlow hL hε0 hε1 w₀)).2

/-- Continuous dependence of `w₀ ↦ gradFlow ... w₀ t` for any fixed `t ≥ 0`. -/
theorem gradFlow_continuous_init {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun w₀ : W => gradFlow hL hε0 hε1 w₀ t) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  have hlip : LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t)))
      (fun w₀ : W => gradFlow hL hε0 hε1 w₀ t) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
    have hdist := gradFlow_dist_le_nonneg hK
      (gradFlow_isGradFlow hL hε0 hε1 w₁) (gradFlow_isGradFlow hL hε0 hε1 w₂) ht
    rw [gradFlow_zero, gradFlow_zero] at hdist
    rw [Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _)), mul_comm]
    exact hdist
  exact hlip.continuous

/-! ### Section 3: Monotone linear combinations `A`, `R`, `S` -/

/-- `A(w) = d - b`. -/
def coordA (w : W) : ℝ := w 2 - w 1

/-- `R(w) = A(w) - a = d - b - a`. -/
def coordR (w : W) : ℝ := coordA w - w 0

/-- `S(w) = A(w) + a = d - b + a`. -/
def coordS (w : W) : ℝ := coordA w + w 0

/-- Derivative of `A` along `∇J`: `gradA = (∇J)_d - (∇J)_b`. -/
def gradA (L : ℕ) (ε : ℝ) (w : W) : ℝ := gradJ L ε w 2 - gradJ L ε w 1

/-- Derivative of `R` along `∇J`: `gradR = (∇J)_d - (∇J)_b - (∇J)_a`. -/
def gradR (L : ℕ) (ε : ℝ) (w : W) : ℝ := gradA L ε w - gradJ L ε w 0

/-- Derivative of `S` along `∇J`: `gradS = (∇J)_d - (∇J)_b + (∇J)_a`. -/
def gradS (L : ℕ) (ε : ℝ) (w : W) : ℝ := gradA L ε w + gradJ L ε w 0

lemma hasDerivAt_coordA {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) (t : ℝ) :
    HasDerivAt (fun u => coordA (w u)) (gradA L ε (w t)) t :=
  (hw t 2).sub (hw t 1)

lemma hasDerivAt_coordR {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) (t : ℝ) :
    HasDerivAt (fun u => coordR (w u)) (gradR L ε (w t)) t :=
  (hasDerivAt_coordA hw t).sub (hw t 0)

lemma hasDerivAt_coordS {L : ℕ} {ε : ℝ} {w : ℝ → W} (hw : IsGradFlow L ε w) (t : ℝ) :
    HasDerivAt (fun u => coordS (w u)) (gradS L ε (w t)) t :=
  (hasDerivAt_coordA hw t).add (hw t 0)

/-- Exact sum representation of `gradA`. -/
lemma gradA_eq_sum (L : ℕ) (ε : ℝ) (w : W) :
    gradA L ε w =
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
        ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ))) := by
  unfold gradA gradJ gradJc
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [feat_two, feat_one]
  ring

lemma dirSign_mul_sub_eq_abs (p c : ℕ) :
    dirSign p c * ((c : ℝ) - (p : ℝ)) = |(c : ℝ) - (p : ℝ)| := by
  unfold dirSign
  split_ifs with hlt hgt
  · have hpos : (0 : ℝ) ≤ (c : ℝ) - (p : ℝ) := by
      have : (p : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_of_lt hlt
      linarith
    rw [one_mul, abs_of_nonneg hpos]
  · have hneg : (c : ℝ) - (p : ℝ) ≤ 0 := by
      have : (c : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hgt
      linarith
    rw [abs_of_nonpos hneg]; ring
  · have heq : p = c := by omega
    subst heq; simp

lemma dirSign_mul_sub_ge_one {p c : ℕ} (hpc : p ≠ c) :
    (1 : ℝ) ≤ dirSign p c * ((c : ℝ) - (p : ℝ)) := by
  rw [dirSign_mul_sub_eq_abs]
  rcases lt_or_gt_of_ne hpc with hlt | hgt
  · have : (p : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Strict positivity `A'(w) > 0` for every finite `w : W`. -/
theorem gradA_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : W) :
    0 < gradA L ε w := by
  rw [gradA_eq_sum]
  have hnonneg : ∀ c ∈ Finset.Icc 1 L,
      0 ≤ coinWeight L ε c *
        ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ))) := by
    intro c hc
    have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
    refine mul_nonneg (le_of_lt (coinWeight_pos hL hε0 hε1)) (Finset.sum_nonneg fun p hp => ?_)
    have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [dirSign_mul_sub_eq_abs]
    exact mul_nonneg (kappa_nonneg w hpL hcL) (abs_nonneg _)
  have hLmem : L ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hL, le_refl L⟩
  have hterm : coinWeight L ε L *
      ∑ p ∈ Finset.range (L + 1), kappa L w p L * (dirSign p L * ((L : ℝ) - (p : ℝ))) ≤
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
        ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ))) :=
    Finset.single_le_sum hnonneg hLmem
  have hpmem : L - 1 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have hinner : kappa L w (L - 1) L * (dirSign (L - 1) L * ((L : ℝ) - ((L - 1 : ℕ) : ℝ))) ≤
      ∑ p ∈ Finset.range (L + 1), kappa L w p L * (dirSign p L * ((L : ℝ) - (p : ℝ))) :=
    Finset.single_le_sum (f := fun p => kappa L w p L * (dirSign p L * ((L : ℝ) - (p : ℝ)))) (fun p hp => by
      have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [dirSign_mul_sub_eq_abs]
      exact mul_nonneg (kappa_nonneg w hpL (le_refl L)) (abs_nonneg _)) hpmem
  have hkpos : 0 < kappa L w (L - 1) L := kappa_left_adj_pos hL w hL (le_refl L)
  have hdiff1 : (1 : ℝ) ≤ dirSign (L - 1) L * ((L : ℝ) - ((L - 1 : ℕ) : ℝ)) :=
    dirSign_mul_sub_ge_one (by omega)
  have hcw : 0 < coinWeight L ε L := coinWeight_pos hL hε0 hε1
  have hpos1 : 0 < kappa L w (L - 1) L * (dirSign (L - 1) L * ((L : ℝ) - ((L - 1 : ℕ) : ℝ))) :=
    mul_pos hkpos (lt_of_lt_of_le zero_lt_one hdiff1)
  have hpos2 : 0 < coinWeight L ε L *
      ∑ p ∈ Finset.range (L + 1), kappa L w p L * (dirSign p L * ((L : ℝ) - (p : ℝ))) :=
    mul_pos hcw (lt_of_lt_of_le hpos1 hinner)
  linarith

/-- Lower bound on `gradA` by any single `(p, c)` sensitivity term (`1 ≤ c ≤ L`, `p ≤ L`, `p ≠ c`). -/
lemma coinWeight_mul_kappa_le_gradA {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : W) {p c : ℕ} (hp : p ≤ L) (hc1 : 1 ≤ c) (hcL : c ≤ L) (hpc : p ≠ c) :
    coinWeight L ε c * kappa L w p c ≤ gradA L ε w := by
  rw [gradA_eq_sum]
  have hcmem : c ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hc1, hcL⟩
  have hpmem : p ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have houter := Finset.single_le_sum (f := fun c' => coinWeight L ε c' *
      ∑ p' ∈ Finset.range (L + 1), kappa L w p' c' * (dirSign p' c' * ((c' : ℝ) - (p' : ℝ))))
    (fun c' hc' => mul_nonneg (le_of_lt (coinWeight_pos hL hε0 hε1))
      (Finset.sum_nonneg fun p' hp' => by
        rw [dirSign_mul_sub_eq_abs]
        exact mul_nonneg (kappa_nonneg w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'))
          (Finset.mem_Icc.mp hc').2) (abs_nonneg _))) hcmem
  have hinner := Finset.single_le_sum (f := fun p' =>
      kappa L w p' c * (dirSign p' c * ((c : ℝ) - (p' : ℝ))))
    (fun p' hp' => by
      rw [dirSign_mul_sub_eq_abs]
      exact mul_nonneg (kappa_nonneg w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp')) hcL)
        (abs_nonneg _)) hpmem
  have h1 : kappa L w p c ≤ kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ))) := by
    have hk0 := kappa_nonneg w hp hcL
    have hd1 := dirSign_mul_sub_ge_one hpc
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hinner) (le_of_lt (coinWeight_pos (c := c) hL hε0 hε1))
  linarith

/-- Coordinate gradient bound: `|gradJ L ε w j| ≤ L * gradA L ε w`. -/
theorem abs_gradJ_le_L_mul_gradA {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : W) (j : Fin 3) :
    |gradJ L ε w j| ≤ (L : ℝ) * gradA L ε w := by
  rw [gradA_eq_sum, Finset.mul_sum]
  unfold gradJ
  calc
    |∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * gradJc L w c j|
      ≤ ∑ c ∈ Finset.Icc 1 L, |coinWeight L ε c * gradJc L w c j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Finset.Icc 1 L, (L : ℝ) * (coinWeight L ε c *
          ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ)))) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
        rw [abs_mul, abs_of_pos (coinWeight_pos hL hε0 hε1)]
        have hre : (L : ℝ) * (coinWeight L ε c *
            ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ)))) =
            coinWeight L ε c *
              ∑ p ∈ Finset.range (L + 1), (L : ℝ) * (kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ)))) := by
          rw [← Finset.mul_sum]; ring
        rw [hre]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (coinWeight_pos hL hε0 hε1))
        unfold gradJc
        calc
          |∑ p ∈ Finset.range (L + 1), kappa L w p c * dirSign p c * feat p c j|
            ≤ ∑ p ∈ Finset.range (L + 1), |kappa L w p c * dirSign p c * feat p c j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ Finset.range (L + 1), (L : ℝ) * (kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ)))) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              by_cases hpc : p = c
              · subst hpc; simp [kappa_self]
              · rw [abs_mul, abs_mul, abs_of_nonneg (kappa_nonneg w hpL hcL),
                  abs_of_nonneg (feat_nonneg p c j)]
                have hds : |dirSign p c| ≤ 1 := by unfold dirSign; split_ifs <;> norm_num
                have hfL := feat_le_L hL hpL hcL j
                have hd1 := dirSign_mul_sub_ge_one hpc
                have hk0 := kappa_nonneg w hpL hcL
                have hf0 := feat_nonneg p c j
                have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
                have h1 : kappa L w p c * |dirSign p c| ≤ kappa L w p c := by nlinarith
                have h2 : kappa L w p c * |dirSign p c| * feat p c j ≤ kappa L w p c * (L : ℝ) := by
                  nlinarith
                have h3 : kappa L w p c * (L : ℝ) ≤ (L : ℝ) * (kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ)))) := by
                  have : kappa L w p c ≤ kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ))) := by nlinarith
                  nlinarith
                linarith

/-- Nonnegativity of `R'(w)` everywhere (Section 3). -/
theorem gradR_nonneg {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : W) :
    0 ≤ gradR L ε w := by
  have heq : gradR L ε w =
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
        ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ) - 1)) := by
    unfold gradR gradA gradJ gradJc
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [feat_zero, feat_one, feat_two]
    ring
  rw [heq]
  refine Finset.sum_nonneg fun c hc => mul_nonneg (le_of_lt (coinWeight_pos hL hε0 hε1))
    (Finset.sum_nonneg fun p hp => ?_)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
  refine mul_nonneg (kappa_nonneg w hpL hcL) ?_
  unfold dirSign
  split_ifs with hlt hgt
  · have : (p : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
    linarith
  · have : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
    linarith
  · norm_num

/-- Nonnegativity of `S'(w)` everywhere (Section 3). -/
theorem gradS_nonneg {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : W) :
    0 ≤ gradS L ε w := by
  have heq : gradS L ε w =
      ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c *
        ∑ p ∈ Finset.range (L + 1), kappa L w p c * (dirSign p c * ((c : ℝ) - (p : ℝ) + 1)) := by
    unfold gradS gradA gradJ gradJc
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [feat_zero, feat_one, feat_two]
    ring
  rw [heq]
  refine Finset.sum_nonneg fun c hc => mul_nonneg (le_of_lt (coinWeight_pos hL hε0 hε1))
    (Finset.sum_nonneg fun p hp => ?_)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
  refine mul_nonneg (kappa_nonneg w hpL hcL) ?_
  unfold dirSign
  split_ifs with hlt hgt
  · have : (p : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
    linarith
  · have : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
    linarith
  · norm_num

/-- Equation (7): `R(t) ≥ R(0)` for all `t ≥ 0`. -/
theorem R_ge_init {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {t : ℝ} (ht : 0 ≤ t) :
    coordR (w 0) ≤ coordR (w t) := by
  have hmono : Monotone (fun u => coordR (w u)) :=
    monotone_of_deriv_nonneg (fun u => (hasDerivAt_coordR hw u).differentiableAt)
      (fun u => by rw [(hasDerivAt_coordR hw u).deriv]; exact gradR_nonneg hL hε0 hε1 (w u))
  exact hmono ht

/-- Equation (8): `S(t) ≥ S(0)` for all `t ≥ 0`. -/
theorem S_ge_init {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {t : ℝ} (ht : 0 ≤ t) :
    coordS (w 0) ≤ coordS (w t) := by
  have hmono : Monotone (fun u => coordS (w u)) :=
    monotone_of_deriv_nonneg (fun u => (hasDerivAt_coordS hw u).differentiableAt)
      (fun u => by rw [(hasDerivAt_coordS hw u).deriv]; exact gradS_nonneg hL hε0 hε1 (w u))
  exact hmono ht

/-- Monotonicity of `A(t)`. -/
theorem coordA_monotone {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) :
    Monotone (fun u => coordA (w u)) :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_coordA hw u).differentiableAt)
    (fun u => by rw [(hasDerivAt_coordA hw u).deriv]; exact le_of_lt (gradA_pos hL hε0 hε1 (w u)))

/-- Displacement bound: `|w t j - w 0 j| ≤ L * (A t - A 0)` for all `t ≥ 0`. -/
lemma coord_disp_le_L_mul_A_diff {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    |w t j - w 0 j| ≤ (L : ℝ) * (coordA (w t) - coordA (w 0)) := by
  have hpos : Monotone (fun u => (L : ℝ) * coordA (w u) - w u j) := by
    refine monotone_of_deriv_nonneg
      (fun u => (((hasDerivAt_coordA hw u).const_mul (L : ℝ)).fun_sub (hw u j)).differentiableAt) fun u => ?_
    have hd := ((hasDerivAt_coordA hw u).const_mul (L : ℝ)).fun_sub (hw u j)
    rw [hd.deriv]
    have hle := (abs_le.mp (abs_gradJ_le_L_mul_gradA hL hε0 hε1 (w u) j)).2
    linarith
  have hneg : Monotone (fun u => (L : ℝ) * coordA (w u) + w u j) := by
    refine monotone_of_deriv_nonneg
      (fun u => (((hasDerivAt_coordA hw u).const_mul (L : ℝ)).fun_add (hw u j)).differentiableAt) fun u => ?_
    have hd := ((hasDerivAt_coordA hw u).const_mul (L : ℝ)).fun_add (hw u j)
    rw [hd.deriv]
    have hle := (abs_le.mp (abs_gradJ_le_L_mul_gradA hL hε0 hε1 (w u) j)).1
    linarith
  have h1 := hpos ht
  have h2 := hneg ht
  rw [abs_le]
  constructor <;> linarith

/-- Equation (5): `A(t) → +∞` as `t → +∞` along every gradient flow trajectory. -/
theorem A_tendsto_atTop {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) :
    Tendsto (fun t => coordA (w t)) atTop atTop := by
  have hmono := coordA_monotone hL hε0 hε1 hw
  rw [tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hbdd : ∀ t : ℝ, 0 ≤ t → coordA (w t) ≤ M := by
    intro t ht
    obtain ⟨t', ht', hlt⟩ := hnot t
    exact le_trans (hmono ht') (le_of_lt hlt)
  -- Then `w t` stays in a compact closed ball around `w 0` for all `t ≥ 0`
  let R : ℝ := (L : ℝ) * (M - coordA (w 0))
  have hR0 : 0 ≤ R := by
    have h0 := hbdd 0 (le_refl 0)
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have hin_ball : ∀ t : ℝ, 0 ≤ t → w t ∈ closedBall (w 0) R := by
    intro t ht
    rw [mem_closedBall, dist_pi_le_iff hR0]
    intro j
    rw [Real.dist_eq]
    have hd := coord_disp_le_L_mul_A_diff hL hε0 hε1 hw ht j
    have hAt := hbdd t ht
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  -- Continuous positive function `gradA L ε` attains a positive minimum on `closedBall (w 0) R`
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  have hcont_A : Continuous (gradA L ε) :=
    ((continuous_apply 2).comp hK.continuous).sub ((continuous_apply 1).comp hK.continuous)
  have hcomp : IsCompact (closedBall (w 0) R) := isCompact_closedBall (w 0) R
  have hne : (closedBall (w 0) R).Nonempty := ⟨w 0, mem_closedBall_self hR0⟩
  obtain ⟨w_min, _, hw_min⟩ := hcomp.exists_isMinOn hne hcont_A.continuousOn
  let m : ℝ := gradA L ε w_min
  have hm_pos : 0 < m := gradA_pos hL hε0 hε1 w_min
  have hderiv_ge : ∀ t : ℝ, 0 ≤ t → m ≤ gradA L ε (w t) :=
    fun t ht => hw_min (hin_ball t ht)
  -- Hence `A(t) - m * t` is monotone on `[0, ∞)`, giving `A(t) ≥ A(0) + m * t`
  have hlin : MonotoneOn (fun u => coordA (w u) - m * u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => ((hasDerivAt_coordA hw u).fun_sub ((hasDerivAt_id' u).const_mul m)).continuousAt.continuousWithinAt)
      (fun u _ => ((hasDerivAt_coordA hw u).fun_sub ((hasDerivAt_id' u).const_mul m)).differentiableAt.differentiableWithinAt)
      fun u hu => ?_
    have hdu : HasDerivAt (fun x => coordA (w x) - m * x) (gradA L ε (w u) - m) u :=
      ((hasDerivAt_coordA hw u).fun_sub ((hasDerivAt_id' u).const_mul m)).congr_deriv (by ring)
    rw [hdu.deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    linarith [hderiv_ge u hu0]
  -- Pick `T > (M - A(0)) / m`
  let T : ℝ := max 0 ((M - coordA (w 0)) / m + 1)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hstep := hlin (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hT0) hT0
  simp only [mul_zero, sub_zero] at hstep
  have hTM : M < coordA (w 0) + m * T := by
    have h1 : (M - coordA (w 0)) / m + 1 ≤ T := le_max_right _ _
    have h2 : M - coordA (w 0) + m ≤ m * T := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
      field_simp at this ⊢
      linarith
    linarith
  linarith [hbdd T hT0]

/-- Elementary Barbalat's lemma: if `J(w(t))` is bounded in `[0, 1]` with derivative
`g(t) = ∑ j, (∇J(w(t))_j)^2` and `g` is globally Lipschitz, then `g(t) → 0`. -/
theorem gradJ_sq_tendsto_zero {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) :
    Tendsto (fun t => ∑ j : Fin 3, (gradJ L ε (w t) j) ^ 2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t => ∑ j : Fin 3, (gradJ L ε (w t) j) ^ 2
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hJ_deriv : ∀ t, HasDerivAt (fun u => J L ε (w u)) (g t) t := by
    intro t
    have h := hasDerivAt_J (L := L) ε (hw t)
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hJ_mono : Monotone (fun u => J L ε (w u)) :=
    monotone_of_deriv_nonneg (fun u => (hJ_deriv u).differentiableAt)
      (fun u => by rw [(hJ_deriv u).deriv]; exact hg_nonneg u)
  -- `g` is globally Lipschitz on `ℝ`
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gradJ L ε
  let B : ℝ := ((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hw_lip : ∀ t₁ t₂ : ℝ, dist (w t₁) (w t₂) ≤ B * |t₁ - t₂| := by
    intro t₁ t₂
    rw [dist_pi_le_iff (by positivity)]
    intro j
    rw [Real.dist_eq]
    have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fun u => w u j) x := fun x => (hw x j).differentiableAt
    have hbound : ∀ x : ℝ, ‖deriv (fun u => w u j) x‖ ≤ B := fun x => by
      rw [(hw x j).deriv, Real.norm_eq_abs]
      exact abs_gradJ_le hL hε0 hε1 (w x) j
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun x _ => hdiff x) (fun x _ => hbound x) convex_univ
      (mem_univ t₂) (mem_univ t₁)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hlip
  let Lg : ℝ := 6 * B * (K : ℝ) * B + 1
  have hLg_pos : 0 < Lg := by positivity
  have hg_lip : ∀ t₁ t₂ : ℝ, |g t₁ - g t₂| ≤ Lg * |t₁ - t₂| := by
    intro t₁ t₂
    have hdiff : g t₁ - g t₂ =
        ∑ j : Fin 3, (gradJ L ε (w t₁) j - gradJ L ε (w t₂) j) *
          (gradJ L ε (w t₁) j + gradJ L ε (w t₂) j) := by
      simp only [g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    calc
      |∑ j : Fin 3, (gradJ L ε (w t₁) j - gradJ L ε (w t₂) j) *
          (gradJ L ε (w t₁) j + gradJ L ε (w t₂) j)|
        ≤ ∑ j : Fin 3, |(gradJ L ε (w t₁) j - gradJ L ε (w t₂) j) *
            (gradJ L ε (w t₁) j + gradJ L ε (w t₂) j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, ((K : ℝ) * (B * |t₁ - t₂|) * (2 * B)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have h1 : |gradJ L ε (w t₁) j - gradJ L ε (w t₂) j| ≤ (K : ℝ) * (B * |t₁ - t₂|) := by
            have hd1 : |gradJ L ε (w t₁) j - gradJ L ε (w t₂) j| ≤
                dist (gradJ L ε (w t₁)) (gradJ L ε (w t₂)) := by
              rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ j
            have hd2 := hK.dist_le_mul (w t₁) (w t₂)
            have hd3 := hw_lip t₁ t₂
            exact le_trans hd1 (le_trans hd2 (mul_le_mul_of_nonneg_left hd3 K.2))
          have h2 : |gradJ L ε (w t₁) j + gradJ L ε (w t₂) j| ≤ 2 * B := by
            have := abs_add_le (gradJ L ε (w t₁) j) (gradJ L ε (w t₂) j)
            have b1 := abs_gradJ_le hL hε0 hε1 (w t₁) j
            have b2 := abs_gradJ_le hL hε0 hε1 (w t₂) j
            linarith
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 6 * B * (K : ℝ) * B * |t₁ - t₂| := by simp [Fin.sum_univ_three]; ring
      _ ≤ Lg * |t₁ - t₂| := by
          have : 0 ≤ |t₁ - t₂| := abs_nonneg _
          dsimp only [Lg]; nlinarith
  -- Now prove `Tendsto g atTop (𝓝 0)`
  rw [Metric.tendsto_atTop]
  intro δ hδ
  by_contra hnot
  push Not at hnot
  -- For any `T`, there exists `t ≥ T` with `g t ≥ δ`
  have hfreq : ∀ T : ℝ, ∃ t ≥ T, δ ≤ g t := by
    intro T
    obtain ⟨t, ht, hge⟩ := hnot T
    refine ⟨t, ht, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t)] at hge
  -- Each such `t` yields a jump in `J` of at least `δ^2 / (4 * Lg)` on `[t, t + h]`
  let h : ℝ := δ / (2 * Lg)
  have hh_pos : 0 < h := by positivity
  have hjump : ∀ t : ℝ, δ ≤ g t → J L ε (w (t + h)) - J L ε (w t) ≥ (δ / 2) * h := by
    intro t hgt
    have hlow : ∀ u ∈ Icc t (t + h), δ / 2 ≤ g u := by
      intro u hu
      have hlip := hg_lip u t
      have habs : |u - t| ≤ h := by
        rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      have hprod : Lg * |u - t| ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left habs (le_of_lt hLg_pos)
        have hLg_h : Lg * h = δ / 2 := by dsimp only [h]; field_simp
        linarith
      have := (abs_le.mp (le_trans hlip hprod)).1
      linarith
    have hmon_loc : MonotoneOn (fun u => J L ε (w u) - (δ / 2) * u) (Icc t (t + h)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t (t + h))
        (fun u _ => ((hJ_deriv u).fun_sub ((hasDerivAt_id' u).const_mul (δ / 2))).continuousAt.continuousWithinAt)
        (fun u _ => ((hJ_deriv u).fun_sub ((hasDerivAt_id' u).const_mul (δ / 2))).differentiableAt.differentiableWithinAt)
        fun u hu => ?_
      have hdu : HasDerivAt (fun x => J L ε (w x) - (δ / 2) * x) (g u - δ / 2) u :=
        ((hJ_deriv u).fun_sub ((hasDerivAt_id' u).const_mul (δ / 2))).congr_deriv (by ring)
      rw [hdu.deriv]
      linarith [hlow u (interior_subset hu)]
    have hstep := hmon_loc ⟨le_refl t, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
    linarith
  -- Construct inductively a sequence `t_k ≥ 0` with `J(w(t_k + h)) ≥ J(w(0)) + (k + 1) * (δ / 2) * h`
  have hind : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ J L ε (w 0) + (n : ℝ) * ((δ / 2) * h) ≤ J L ε (w t) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_refl 0, by simp⟩
    | succ n ih =>
      obtain ⟨tₙ, htₙ0, hJₙ⟩ := ih
      obtain ⟨t, ht_ge, hgt⟩ := hfreq tₙ
      refine ⟨t + h, by linarith, ?_⟩
      have h1 : J L ε (w tₙ) ≤ J L ε (w t) := hJ_mono ht_ge
      have h2 := hjump t hgt
      push_cast
      linarith
  -- Choose `N` large enough that `N * (δ / 2) * h > 1`
  have hstep_pos : 0 < (δ / 2) * h := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((δ / 2) * h))
  obtain ⟨tN, _, hJN⟩ := hind N
  have hN_gt : 1 < (N : ℝ) * ((δ / 2) * h) := by
    rwa [div_lt_iff₀ hstep_pos] at hN
  have hJ0 : 0 ≤ J L ε (w 0) := by
    unfold J
    exact Finset.sum_nonneg fun c _ => mul_nonneg (le_of_lt (coinWeight_pos hL hε0 hε1)) (Jc_nonneg L (w 0) c)
  have hJ1 : J L ε (w tN) ≤ 1 := J_le_one hL hε0 hε1 (w tN)
  linarith

/-- Equation (6): `gradJ L ε (w t) j → 0` for each coordinate `j : Fin 3`. -/
theorem gradJ_tendsto_zero {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) (j : Fin 3) :
    Tendsto (fun t => gradJ L ε (w t) j) atTop (𝓝 0) := by
  have hsq := gradJ_sq_tendsto_zero hL hε0 hε1 hw
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro δ hδ
  obtain ⟨T, hT⟩ := hsq (δ ^ 2) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h1 := hT t ht
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, (gradJ L ε (w t) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg hsum_nonneg] at h1
  have hsingle : (gradJ L ε (w t) j) ^ 2 ≤ ∑ i : Fin 3, (gradJ L ε (w t) i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hlt : (gradJ L ε (w t) j) ^ 2 < δ ^ 2 := lt_of_le_of_lt hsingle h1
  nlinarith [sq_abs (gradJ L ε (w t) j), abs_nonneg (gradJ L ε (w t) j)]

/-- Equation (6): `κ_{p,c}(w(t)) → 0` for every `1 ≤ c ≤ L`, `p ≤ L`, `p ≠ c`. -/
theorem kappa_tendsto_zero {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {p c : ℕ} (hp : p ≤ L) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hpc : p ≠ c) :
    Tendsto (fun t => kappa L (w t) p c) atTop (𝓝 0) := by
  have hA0 : Tendsto (fun t => gradA L ε (w t)) atTop (𝓝 0) := by
    have h2 := gradJ_tendsto_zero hL hε0 hε1 hw 2
    have h1 := gradJ_tendsto_zero hL hε0 hε1 hw 1
    simpa [gradA] using h2.sub h1
  have hcw : 0 < coinWeight L ε c := coinWeight_pos hL hε0 hε1
  have hdiv : Tendsto (fun t => gradA L ε (w t) / coinWeight L ε c) atTop (𝓝 0) := by
    simpa using hA0.div_const (coinWeight L ε c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun t => kappa_nonneg (w t) hp hcL) fun t => ?_
  rw [le_div_iff₀ hcw, mul_comm]
  exact coinWeight_mul_kappa_le_gradA hL hε0 hε1 (w t) hp hc1 hcL hpc

/-! ### Section 4 (Lemma 1): Adjacent logits diverge to `+∞` or `-∞` -/

/-- Helper: if a continuous function `f : ℝ → ℝ` satisfies `|f t| → +∞`, then either
`f t → +∞` or `f t → -∞`. -/
lemma tendsto_atTop_or_atBot_of_abs_tendsto_atTop {f : ℝ → ℝ} (hf : Continuous f)
    (habs : Tendsto (fun t => |f t|) atTop atTop) :
    Tendsto f atTop atTop ∨ Tendsto f atTop atBot := by
  rw [tendsto_atTop_atTop] at habs
  obtain ⟨T0, hT0⟩ := habs 1
  by_cases hsign : 0 < f T0
  · left
    have hpos_all : ∀ t ≥ T0, 0 < f t := by
      intro t ht
      by_contra hle
      push Not at hle
      have h0mem : (0 : ℝ) ∈ Icc (f t) (f T0) := ⟨hle, le_of_lt hsign⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht hf.continuousOn h0mem
      have hs_ge : 1 ≤ |f s| := hT0 s hs.1
      rw [hfs, abs_zero] at hs_ge
      linarith
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨T1, hT1⟩ := habs M
    refine ⟨max T0 T1, fun t ht => ?_⟩
    have h1 := hT1 t (le_trans (le_max_right T0 T1) ht)
    have h2 := hpos_all t (le_trans (le_max_left T0 T1) ht)
    rwa [abs_of_pos h2] at h1
  · right
    have hneg0 : f T0 < 0 := by
      have h1 := hT0 T0 (le_refl T0)
      push Not at hsign
      by_contra hge
      push Not at hge
      have : f T0 = 0 := le_antisymm hsign hge
      rw [this, abs_zero] at h1
      linarith
    have hneg_all : ∀ t ≥ T0, f t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have h0mem : (0 : ℝ) ∈ Icc (f T0) (f t) := ⟨le_of_lt hneg0, hge⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht hf.continuousOn h0mem
      have hs_ge : 1 ≤ |f s| := hT0 s hs.1
      rw [hfs, abs_zero] at hs_ge
      linarith
    rw [tendsto_atTop_atBot]
    intro M
    obtain ⟨T1, hT1⟩ := habs (-M)
    refine ⟨max T0 T1, fun t ht => ?_⟩
    have h1 := hT1 t (le_trans (le_max_right T0 T1) ht)
    have h2 := hneg_all t (le_trans (le_max_left T0 T1) ht)
    rw [abs_of_neg h2] at h1
    linarith

lemma sigmoid_monotone : Monotone sigmoid := by
  intro x y hxy
  rw [sigmoid, sigmoid, ← one_div, ← one_div]
  have h1 : 0 < 1 + Real.exp (-y) := by positivity
  have h2 : 1 + Real.exp (-y) ≤ 1 + Real.exp (-x) := by
    have : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    linarith
  exact one_div_le_one_div_of_le h1 h2

/-- Lemma 1 (left-adjacent logits): for every `1 ≤ c ≤ L`,
`ℓ_c(t) = z_{c-1, c}(w(t))` tends to either `+∞` or `-∞`. -/
theorem left_adj_tendsto_atTop_or_atBot {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {c : ℕ} (hc1 : 1 ≤ c) (hcL : c ≤ L) :
    Tendsto (fun t => logit (w t) (c - 1) c) atTop atTop ∨
    Tendsto (fun t => logit (w t) (c - 1) c) atTop atBot := by
  have hcont : Continuous (fun t => logit (w t) (c - 1) c) :=
    ((hw.continuous_coord 0).add ((hw.continuous_coord 1).mul continuous_const)).add
      ((hw.continuous_coord 2).mul continuous_const)
  refine tendsto_atTop_or_atBot_of_abs_tendsto_atTop hcont ?_
  have hkap := kappa_tendsto_zero hL hε0 hε1 hw (p := c - 1) (by omega) hc1 hcL (by omega)
  rw [Metric.tendsto_atTop] at hkap
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 0
  let δ : ℝ := sigmoid (-M') * (1 - sigmoid M') ^ horizon L / ((L : ℝ) + 1)
  have hδ : 0 < δ := by
    have h1 := sigmoid_pos (-M')
    have h2 : 0 < 1 - sigmoid M' := by linarith [sigmoid_lt_one M']
    positivity
  obtain ⟨T, hT⟩ := hkap δ hδ
  refine ⟨T, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hleM' : |logit (w t) (c - 1) c| ≤ M' := le_trans (le_of_lt hlt) (le_max_left M 0)
  have hbounds := abs_le.mp hleM'
  have hr_ge : sigmoid (-M') ≤ probRight (w t) (c - 1) c := sigmoid_monotone hbounds.1
  have h1mr_ge : 1 - sigmoid M' ≤ 1 - probRight (w t) (c - 1) c := by
    unfold probRight; linarith [sigmoid_monotone hbounds.2]
  have h1mr_pos : 0 ≤ 1 - sigmoid M' := by linarith [sigmoid_lt_one M']
  have hpow : (1 - sigmoid M') ^ horizon L ≤ (1 - probRight (w t) (c - 1) c) ^ horizon L :=
    pow_le_pow_left₀ h1mr_pos h1mr_ge _
  have hprod : sigmoid (-M') * (1 - sigmoid M') ^ horizon L ≤
      probRight (w t) (c - 1) c * (1 - probRight (w t) (c - 1) c) ^ horizon L :=
    mul_le_mul hr_ge hpow (by positivity) (le_of_lt (probRight_pos _ _ _))
  have hkap_ge : δ ≤ kappa L (w t) (c - 1) c :=
    le_trans (div_le_div_of_nonneg_right hprod (by positivity))
      (kappa_left_adj_ge hL (w t) hc1 hcL)
  have hkap_lt := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kappa_nonneg (w t) (by omega) hcL)] at hkap_lt
  linarith

/-- Lemma 1 (right-adjacent logits): for every `1 ≤ c < L`,
`q_c(t) = z_{c+1, c}(w(t))` tends to either `+∞` or `-∞`. -/
theorem right_adj_tendsto_atTop_or_atBot {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → W} (hw : IsGradFlow L ε w) {c : ℕ} (hc1 : 1 ≤ c) (hcL : c < L) :
    Tendsto (fun t => logit (w t) (c + 1) c) atTop atTop ∨
    Tendsto (fun t => logit (w t) (c + 1) c) atTop atBot := by
  have hcont : Continuous (fun t => logit (w t) (c + 1) c) :=
    ((hw.continuous_coord 0).add ((hw.continuous_coord 1).mul continuous_const)).add
      ((hw.continuous_coord 2).mul continuous_const)
  refine tendsto_atTop_or_atBot_of_abs_tendsto_atTop hcont ?_
  have hkap := kappa_tendsto_zero hL hε0 hε1 hw (p := c + 1) (by omega) hc1 (le_of_lt hcL) (by omega)
  rw [Metric.tendsto_atTop] at hkap
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 0
  let δ : ℝ := sigmoid (-M') ^ horizon L * (1 - sigmoid M') / ((L : ℝ) + 1)
  have hδ : 0 < δ := by
    have h1 := sigmoid_pos (-M')
    have h2 : 0 < 1 - sigmoid M' := by linarith [sigmoid_lt_one M']
    positivity
  obtain ⟨T, hT⟩ := hkap δ hδ
  refine ⟨T, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hleM' : |logit (w t) (c + 1) c| ≤ M' := le_trans (le_of_lt hlt) (le_max_left M 0)
  have hbounds := abs_le.mp hleM'
  have hr_ge : sigmoid (-M') ≤ probRight (w t) (c + 1) c := sigmoid_monotone hbounds.1
  have h1mr_ge : 1 - sigmoid M' ≤ 1 - probRight (w t) (c + 1) c := by
    unfold probRight; linarith [sigmoid_monotone hbounds.2]
  have hpow : sigmoid (-M') ^ horizon L ≤ probRight (w t) (c + 1) c ^ horizon L :=
    pow_le_pow_left₀ (le_of_lt (sigmoid_pos (-M'))) hr_ge _
  have hprod : sigmoid (-M') ^ horizon L * (1 - sigmoid M') ≤
      probRight (w t) (c + 1) c ^ horizon L * (1 - probRight (w t) (c + 1) c) :=
    mul_le_mul hpow h1mr_ge (by linarith [sigmoid_lt_one M']) (pow_nonneg (le_of_lt (probRight_pos _ _ _)) _)
  have hkap_ge : δ ≤ kappa L (w t) (c + 1) c :=
    le_trans (div_le_div_of_nonneg_right hprod (by positivity))
      (kappa_right_adj_ge hL (w t) hcL)
  have hkap_lt := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kappa_nonneg (w t) (by omega) (le_of_lt hcL))] at hkap_lt
  linarith

end

end MAIS.O87
