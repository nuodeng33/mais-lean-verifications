import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Card
import MAIS.O87.Model

/-!
# MAIS-O87: Policy Gradient Formula, Occupancy, and Quantitative Bounds

This module formalizes Sections 2, 4, and 5.1 of Robert Sneiderman's paper
*"A negative solution to MAIS-O87"* (September 2026):
- State occupancy `occ L w t s₀ c p` and sensitivity `kappa L w p c`,
- Exact policy-gradient formula `gradJ L ε w` and chain-rule derivative `hasDerivAt_J`,
- Sign-split `gradJc = Pc - Nc`,
- Exact lower bounds on adjacent sensitivities (Eqs. 9–10),
- Exponential upper bounds on `Pc` and `P1` (Eqs. 11–12) and lower bound on `Nc` (Eq. 13),
- Global boundedness and Lipschitz continuity of `gradJ L ε` (needed for global ODE existence
  and Barbalat's lemma in `MAIS.O87.Flow`).
-/

namespace MAIS.O87

open scoped BigOperators

noncomputable section

/-! ### Coordinate feature vector and directional derivative of logits -/

/-- Feature vector `(1, p, c)` for state `(p, c)`. -/
def feat (p c : ℕ) : W := ![1, (p : ℝ), (c : ℝ)]

@[simp] lemma feat_zero (p c : ℕ) : feat p c 0 = 1 := rfl
@[simp] lemma feat_one (p c : ℕ) : feat p c 1 = (p : ℝ) := rfl
@[simp] lemma feat_two (p c : ℕ) : feat p c 2 = (c : ℝ) := rfl

lemma feat_nonneg (p c : ℕ) (j : Fin 3) : 0 ≤ feat p c j := by
  fin_cases j <;> simp [feat]

lemma feat_le_L {L p c : ℕ} (hL : 1 ≤ L) (hp : p ≤ L) (hc : c ≤ L) (j : Fin 3) :
    feat p c j ≤ (L : ℝ) := by
  fin_cases j
  · simp [feat]; exact_mod_cast hL
  · simp [feat]; exact_mod_cast hp
  · simp [feat]; exact_mod_cast hc

lemma logit_eq_sum_feat (w : W) (p c : ℕ) :
    logit w p c = ∑ j : Fin 3, w j * feat p c j := by
  simp [logit, feat, Fin.sum_univ_three]

/-- Directional derivative of `logit w p c` along velocity `dw : W`. -/
def dLogit (dw : W) (p c : ℕ) : ℝ :=
  ∑ j : Fin 3, dw j * feat p c j

lemma hasDerivAt_logit {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) (p c : ℕ) :
    HasDerivAt (fun u => logit (w u) p c) (dLogit dw p c) u₀ := by
  have h1 : HasDerivAt (fun u => w u 0 + w u 1 * (p : ℝ) + w u 2 * (c : ℝ))
      (dw 0 + dw 1 * (p : ℝ) + dw 2 * (c : ℝ)) u₀ :=
    ((hw 0).add ((hw 1).mul_const (p : ℝ))).add ((hw 2).mul_const (c : ℝ))
  have heq : dw 0 + dw 1 * (p : ℝ) + dw 2 * (c : ℝ) = dLogit dw p c := by
    simp [dLogit, feat, Fin.sum_univ_three]
  rw [heq] at h1
  exact h1

lemma hasDerivAt_probRight {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) (p c : ℕ) :
    HasDerivAt (fun u => probRight (w u) p c)
      (probRight (w u₀) p c * (1 - probRight (w u₀) p c) * dLogit dw p c) u₀ := by
  have hsig := hasDerivAt_sigmoid (logit (w u₀) p c)
  have hlog := hasDerivAt_logit hw p c
  simpa [probRight, Function.comp_def] using hsig.comp u₀ hlog

/-! ### Occupancy probabilities and sensitivity `kappa` -/

/-- Probability of starting at `s₀`, staying off `c` for times `0, ..., t - 1`,
and being at state `p ≠ c` at time `t`. -/
def occ (L : ℕ) (w : W) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, s₀, c, p => if s₀ = p ∧ s₀ ≠ c then 1 else 0
  | t + 1, s₀, c, p =>
      if s₀ = c then 0
      else (1 - probRight w s₀ c) * occ L w t (stepLeft s₀) c p +
           probRight w s₀ c * occ L w t (stepRight L s₀) c p

lemma occ_nonneg (L : ℕ) (w : W) (t s₀ c p : ℕ) : 0 ≤ occ L w t s₀ c p := by
  induction t generalizing s₀ with
  | zero =>
    unfold occ
    split_ifs <;> norm_num
  | succ t ih =>
    unfold occ
    split_ifs
    · exact le_refl 0
    · have h1 := le_of_lt (one_sub_probRight_pos w s₀ c)
      have h2 := le_of_lt (probRight_pos w s₀ c)
      have h3 := ih (stepLeft s₀)
      have h4 := ih (stepRight L s₀)
      positivity

lemma occ_self_target (L : ℕ) (w : W) (t c p : ℕ) : occ L w t c c p = 0 := by
  cases t <;> simp [occ]

lemma occ_eq_zero_of_eq (L : ℕ) (w : W) (t s₀ c : ℕ) : occ L w t s₀ c c = 0 := by
  induction t generalizing s₀ with
  | zero => simp [occ]
  | succ t ih =>
    unfold occ
    split_ifs
    · rfl
    · rw [ih, ih]; ring

lemma occ_zero_self (L : ℕ) (w : W) {p c : ℕ} (hpc : p ≠ c) : occ L w 0 p c p = 1 := by
  simp [occ, hpc]

lemma occ_eq_zero_of_lt_gt (L : ℕ) (w : W) (t : ℕ) :
    ∀ s₀ c p, s₀ < c → c < p → occ L w t s₀ c p = 0 := by
  induction t with
  | zero =>
    intro s₀ c p hsc hcp
    simp only [occ]
    have hne : s₀ ≠ p := by omega
    simp [hne]
  | succ t ih =>
    intro s₀ c p hsc hcp
    have hne : s₀ ≠ c := ne_of_lt hsc
    simp only [occ, hne, ↓reduceIte]
    have hl : stepLeft s₀ < c := by unfold stepLeft; omega
    rw [ih (stepLeft s₀) c p hl hcp, mul_zero, zero_add]
    by_cases hr : stepRight L s₀ = c
    · rw [hr, occ_self_target, mul_zero]
    · have hlt : stepRight L s₀ < c := by
        unfold stepRight at hr ⊢
        have hle : min (s₀ + 1) L ≤ s₀ + 1 := min_le_left _ _
        omega
      rw [ih (stepRight L s₀) c p hlt hcp, mul_zero]

lemma occ_eq_zero_of_gt_lt (L : ℕ) (w : W) (t : ℕ) :
    ∀ s₀ c p, s₀ ≤ L → c < s₀ → p < c → occ L w t s₀ c p = 0 := by
  induction t with
  | zero =>
    intro s₀ c p _ hcs hpc
    simp only [occ]
    have hne : s₀ ≠ p := by omega
    simp [hne]
  | succ t ih =>
    intro s₀ c p hsL hcs hpc
    have hne : s₀ ≠ c := ne_of_gt hcs
    simp only [occ, hne, ↓reduceIte]
    have hrL : stepRight L s₀ ≤ L := by unfold stepRight; exact min_le_right _ _
    have hr : c < stepRight L s₀ := by unfold stepRight; exact lt_min (by omega) (by omega)
    rw [ih (stepRight L s₀) c p hrL hr hpc, mul_zero, add_zero]
    by_cases hl : stepLeft s₀ = c
    · rw [hl, occ_self_target, mul_zero]
    · have hlL : stepLeft s₀ ≤ L := by unfold stepLeft; omega
      have hgt : c < stepLeft s₀ := by unfold stepLeft at hl ⊢; omega
      rw [ih (stepLeft s₀) c p hlL hgt hpc, mul_zero]

lemma sum_occ_le_one (L : ℕ) (w : W) (t : ℕ) :
    ∀ s₀ c, ∑ p ∈ Finset.range (L + 1), occ L w t s₀ c p ≤ 1 := by
  induction t with
  | zero =>
    intro s₀ c
    by_cases hmem : s₀ ∈ Finset.range (L + 1)
    · rw [Finset.sum_eq_single s₀]
      · unfold occ; split_ifs <;> norm_num
      · intro p _ hp
        unfold occ
        have hne : s₀ ≠ p := Ne.symm hp
        simp [hne]
      · intro h; exact absurd hmem h
    · have hzero : ∀ p ∈ Finset.range (L + 1), occ L w 0 s₀ c p = 0 := by
        intro p hp
        unfold occ
        have hne : s₀ ≠ p := fun heq => hmem (heq ▸ hp)
        simp [hne]
      rw [Finset.sum_eq_zero hzero]
      norm_num
  | succ t ih =>
    intro s₀ c
    by_cases hsc : s₀ = c
    · subst hsc
      simp [occ_self_target]
    · simp only [occ, hsc, ↓reduceIte]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := le_of_lt (one_sub_probRight_pos w s₀ c)
      have h2 := le_of_lt (probRight_pos w s₀ c)
      have h3 := ih (stepLeft s₀) c
      have h4 := ih (stepRight L s₀) c
      nlinarith

/-- Direction sign `y_{p,c} = sign(c - p)`. -/
def dirSign (p c : ℕ) : ℝ :=
  if p < c then 1 else if c < p then -1 else 0

/-- Nonnegative step-advantage gap `|V_k(p⁺, c) - V_k(p⁻, c)|` in the direction of `c`. -/
def advGap (L : ℕ) (w : W) (k p c : ℕ) : ℝ :=
  if p < c then V L w k (stepRight L p) c - V L w k (stepLeft p) c
  else if c < p then V L w k (stepLeft p) c - V L w k (stepRight L p) c
  else 0

lemma advGap_nonneg {L : ℕ} (w : W) (k : ℕ) {p c : ℕ} (hp : p ≤ L) (hc : c ≤ L) :
    0 ≤ advGap L w k p c := by
  unfold advGap
  split_ifs with hlt hgt
  · have h1 : stepLeft p ≤ stepRight L p := by
      unfold stepLeft stepRight; exact le_min (by omega) (by omega)
    have h2 : stepRight L p ≤ c := by
      unfold stepRight; exact le_trans (min_le_left _ _) (by omega)
    linarith [V_mono_left (L := L) w k h1 h2]
  · have h1 : c ≤ stepLeft p := by unfold stepLeft; omega
    have h2 : stepLeft p ≤ stepRight L p := by
      unfold stepLeft stepRight; exact le_min (by omega) (by omega)
    linarith [V_antitone_right (L := L) w (c := c) k h1 h2 (by unfold stepLeft; omega)]
  · exact le_refl 0

lemma advGap_le_one (L : ℕ) (w : W) (k p c : ℕ) :
    advGap L w k p c ≤ 1 := by
  unfold advGap
  split_ifs
  · linarith [V_le_one L w k (stepRight L p) c, V_nonneg L w k (stepLeft p) c]
  · linarith [V_le_one L w k (stepLeft p) c, V_nonneg L w k (stepRight L p) c]
  · norm_num

lemma diff_V_eq_dirSign_mul_advGap (L : ℕ) (w : W) (k p c : ℕ) (hpc : p ≠ c) :
    V L w k (stepRight L p) c - V L w k (stepLeft p) c =
      dirSign p c * advGap L w k p c := by
  unfold dirSign advGap
  rcases lt_or_gt_of_ne hpc with hlt | hgt
  · simp [hlt]
  · have hnot : ¬ p < c := by omega
    simp [hnot, hgt]

/-- Policy-gradient sensitivity `κ_{p,c}(w)` from Eq. (3). -/
def kappa (L : ℕ) (w : W) (p c : ℕ) : ℝ :=
  (1 / ((L : ℝ) + 1)) *
    ∑ s₀ ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (horizon L),
        occ L w t s₀ c p *
          probRight w p c * (1 - probRight w p c) *
          advGap L w (horizon L - 1 - t) p c

lemma kappa_nonneg {L : ℕ} (w : W) {p c : ℕ} (hp : p ≤ L) (hc : c ≤ L) :
    0 ≤ kappa L w p c := by
  unfold kappa
  have hL : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) := by positivity
  refine mul_nonneg hL (Finset.sum_nonneg fun s₀ _ => Finset.sum_nonneg fun t _ => ?_)
  have h1 := occ_nonneg L w t s₀ c p
  have h2 := le_of_lt (probRight_pos w p c)
  have h3 := le_of_lt (one_sub_probRight_pos w p c)
  have h4 := advGap_nonneg w (horizon L - 1 - t) hp hc
  positivity

lemma kappa_self (L : ℕ) (w : W) (c : ℕ) : kappa L w c c = 0 := by
  unfold kappa
  simp [occ_eq_zero_of_eq]

/-- Gradient of `J_c(w)` (Eq. 2). -/
def gradJc (L : ℕ) (w : W) (c : ℕ) (j : Fin 3) : ℝ :=
  ∑ p ∈ Finset.range (L + 1), kappa L w p c * dirSign p c * feat p c j

/-- Gradient of `J(w)` (Eq. 2). -/
def gradJ (L : ℕ) (ε : ℝ) (w : W) (j : Fin 3) : ℝ :=
  ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * gradJc L w c j

/-- Positive (`p < c`) part `P_c` of `∇J_c` (Section 5.1). -/
def Pc (L : ℕ) (w : W) (c : ℕ) (j : Fin 3) : ℝ :=
  ∑ p ∈ Finset.range c, kappa L w p c * feat p c j

/-- Negative-magnitude (`p > c`) part `N_c` of `∇J_c` (Section 5.1). -/
def Nc (L : ℕ) (w : W) (c : ℕ) (j : Fin 3) : ℝ :=
  ∑ p ∈ Finset.Icc (c + 1) L, kappa L w p c * feat p c j

lemma Pc_nonneg {L : ℕ} (w : W) {c : ℕ} (hc : c ≤ L) (j : Fin 3) :
    0 ≤ Pc L w c j :=
  Finset.sum_nonneg fun p hp => mul_nonneg (kappa_nonneg w (by have := Finset.mem_range.mp hp; omega) hc) (feat_nonneg p c j)

lemma Nc_nonneg {L : ℕ} (w : W) {c : ℕ} (hc : c ≤ L) (j : Fin 3) :
    0 ≤ Nc L w c j :=
  Finset.sum_nonneg fun p hp => mul_nonneg (kappa_nonneg w (Finset.mem_Icc.mp hp).2 hc) (feat_nonneg p c j)

lemma Nc_top (L : ℕ) (w : W) (j : Fin 3) : Nc L w L j = 0 := by
  unfold Nc
  have hemp : Finset.Icc (L + 1) L = ∅ := by
    ext x; simp
  rw [hemp, Finset.sum_empty]

lemma gradJc_eq_Pc_sub_Nc {L : ℕ} (w : W) {c : ℕ} (hc : c ≤ L) (j : Fin 3) :
    gradJc L w c j = Pc L w c j - Nc L w c j := by
  unfold gradJc Pc Nc
  have hsplit : Finset.range (L + 1) =
      (Finset.range c ∪ {c}) ∪ Finset.Icc (c + 1) L := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.range c) {c} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]
    omega
  have hdisj2 : Disjoint (Finset.range c ∪ {c}) (Finset.Icc (c + 1) L) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
    simp only [Finset.mem_Icc] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hmid : kappa L w c c * dirSign c c * feat c c j = 0 := by simp [kappa_self]
  have hleft : ∑ p ∈ Finset.range c, kappa L w p c * dirSign p c * feat p c j =
      ∑ p ∈ Finset.range c, kappa L w p c * feat p c j := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    simp [dirSign, hp]
  have hright : ∑ p ∈ Finset.Icc (c + 1) L, kappa L w p c * dirSign p c * feat p c j =
      - ∑ p ∈ Finset.Icc (c + 1) L, kappa L w p c * feat p c j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    have hnot : ¬ p < c := by omega
    have hgt : c < p := by omega
    simp [dirSign, hnot, hgt]
  rw [hmid, add_zero, hleft, hright, sub_eq_add_neg]

/-! ### Exact chain-rule derivative of `V`, `Jc`, and `J` -/

lemma hasDerivAt_V {L : ℕ} {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) (c : ℕ) (h : ℕ) :
    ∀ s₀ : ℕ, s₀ ≤ L →
      HasDerivAt (fun u => V L (w u) h s₀ c)
        (∑ t ∈ Finset.range h, ∑ p ∈ Finset.range (L + 1),
          occ L (w u₀) t s₀ c p *
            probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
            (V L (w u₀) (h - 1 - t) (stepRight L p) c -
             V L (w u₀) (h - 1 - t) (stepLeft p) c) *
            dLogit dw p c) u₀ := by
  induction h with
  | zero =>
    intro s₀ _
    simp only [V, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const u₀ _
  | succ h ih =>
    intro s₀ hs₀
    by_cases hsc : s₀ = c
    · subst hsc
      have hconst : (fun u => V L (w u) (h + 1) s₀ s₀) = fun _ => (1 : ℝ) := by
        ext u; exact V_self L (w u) (h + 1) s₀
      rw [hconst]
      have hzero : (∑ t ∈ Finset.range (h + 1), ∑ p ∈ Finset.range (L + 1),
          occ L (w u₀) t s₀ s₀ p *
            probRight (w u₀) p s₀ * (1 - probRight (w u₀) p s₀) *
            (V L (w u₀) (h + 1 - 1 - t) (stepRight L p) s₀ -
             V L (w u₀) (h + 1 - 1 - t) (stepLeft p) s₀) *
            dLogit dw p s₀) = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun p _ => ?_
        simp [occ_self_target]
      rw [hzero]
      exact hasDerivAt_const u₀ 1
    · have hfun : (fun u => V L (w u) (h + 1) s₀ c) =
          fun u => (1 - probRight (w u) s₀ c) * V L (w u) h (stepLeft s₀) c +
                   probRight (w u) s₀ c * V L (w u) h (stepRight L s₀) c := by
        ext u; simp [V, hsc]
      rw [hfun]
      have hr := hasDerivAt_probRight hw s₀ c
      have h1mr : HasDerivAt (fun u => 1 - probRight (w u) s₀ c)
          (-(probRight (w u₀) s₀ c * (1 - probRight (w u₀) s₀ c) * dLogit dw s₀ c)) u₀ :=
        hr.const_sub 1
      have hl_le : stepLeft s₀ ≤ L := by unfold stepLeft; omega
      have hr_le : stepRight L s₀ ≤ L := by unfold stepRight; omega
      have hVl := ih (stepLeft s₀) hl_le
      have hVr := ih (stepRight L s₀) hr_le
      have hcomb := (h1mr.mul hVl).add (hr.mul hVr)
      refine hcomb.congr_deriv ?_
      rw [Finset.sum_range_succ']
      -- t = 0 term
      have ht0 : ∑ p ∈ Finset.range (L + 1),
          occ L (w u₀) 0 s₀ c p *
            probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
            (V L (w u₀) (h + 1 - 1 - 0) (stepRight L p) c -
             V L (w u₀) (h + 1 - 1 - 0) (stepLeft p) c) *
            dLogit dw p c =
          probRight (w u₀) s₀ c * (1 - probRight (w u₀) s₀ c) *
            (V L (w u₀) h (stepRight L s₀) c - V L (w u₀) h (stepLeft s₀) c) *
            dLogit dw s₀ c := by
        rw [Finset.sum_eq_single s₀]
        · have hoc : occ L (w u₀) 0 s₀ c s₀ = 1 := occ_zero_self L (w u₀) hsc
          simp [hoc]
        · intro p _ hp
          have hoc : occ L (w u₀) 0 s₀ c p = 0 := by
            unfold occ
            have hne : s₀ ≠ p := Ne.symm hp
            simp [hne]
          simp [hoc]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      -- t + 1 terms
      have htsucc : ∑ t ∈ Finset.range h, ∑ p ∈ Finset.range (L + 1),
          occ L (w u₀) (t + 1) s₀ c p *
            probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
            (V L (w u₀) (h + 1 - 1 - (t + 1)) (stepRight L p) c -
             V L (w u₀) (h + 1 - 1 - (t + 1)) (stepLeft p) c) *
            dLogit dw p c =
          (1 - probRight (w u₀) s₀ c) *
            (∑ t ∈ Finset.range h, ∑ p ∈ Finset.range (L + 1),
              occ L (w u₀) t (stepLeft s₀) c p *
                probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
                (V L (w u₀) (h - 1 - t) (stepRight L p) c -
                 V L (w u₀) (h - 1 - t) (stepLeft p) c) *
                dLogit dw p c) +
          probRight (w u₀) s₀ c *
            (∑ t ∈ Finset.range h, ∑ p ∈ Finset.range (L + 1),
              occ L (w u₀) t (stepRight L s₀) c p *
                probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
                (V L (w u₀) (h - 1 - t) (stepRight L p) c -
                 V L (w u₀) (h - 1 - t) (stepLeft p) c) *
                dLogit dw p c) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => ?_
        have hsub : h + 1 - 1 - (t + 1) = h - 1 - t := by omega
        rw [hsub]
        simp only [occ, hsc, ↓reduceIte]
        ring
      rw [ht0, htsucc]
      ring

theorem hasDerivAt_Jc {L : ℕ} {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) (c : ℕ) :
    HasDerivAt (fun u => Jc L (w u) c)
      (∑ j : Fin 3, gradJc L (w u₀) c j * dw j) u₀ := by
  unfold Jc
  have hsum : HasDerivAt (fun u => ∑ s₀ ∈ Finset.range (L + 1), V L (w u) (horizon L) s₀ c)
      (∑ s₀ ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (horizon L), ∑ p ∈ Finset.range (L + 1),
          occ L (w u₀) t s₀ c p *
            probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
            (V L (w u₀) (horizon L - 1 - t) (stepRight L p) c -
             V L (w u₀) (horizon L - 1 - t) (stepLeft p) c) *
            dLogit dw p c) u₀ := by
    refine HasDerivAt.fun_sum fun s₀ hs₀ => ?_
    exact hasDerivAt_V hw c (horizon L) s₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₀))
  have hmul := hsum.const_mul (1 / ((L : ℝ) + 1))
  refine hmul.congr_deriv ?_
  -- Rearrange sums to match `∑ j, gradJc L (w u₀) c j * dw j`
  have hswap :
      (1 / ((L : ℝ) + 1)) *
        ∑ s₀ ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (horizon L), ∑ p ∈ Finset.range (L + 1),
            occ L (w u₀) t s₀ c p *
              probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
              (V L (w u₀) (horizon L - 1 - t) (stepRight L p) c -
               V L (w u₀) (horizon L - 1 - t) (stepLeft p) c) *
              dLogit dw p c =
      ∑ p ∈ Finset.range (L + 1), kappa L (w u₀) p c * dirSign p c * dLogit dw p c := by
    calc
      (1 / ((L : ℝ) + 1)) *
          ∑ s₀ ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (horizon L), ∑ p ∈ Finset.range (L + 1),
              occ L (w u₀) t s₀ c p *
                probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
                (V L (w u₀) (horizon L - 1 - t) (stepRight L p) c -
                 V L (w u₀) (horizon L - 1 - t) (stepLeft p) c) *
                dLogit dw p c
        = (1 / ((L : ℝ) + 1)) *
            ∑ s₀ ∈ Finset.range (L + 1),
              ∑ p ∈ Finset.range (L + 1),
                ∑ t ∈ Finset.range (horizon L),
                  occ L (w u₀) t s₀ c p *
                    probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
                    (dirSign p c * advGap L (w u₀) (horizon L - 1 - t) p c) *
                    dLogit dw p c := by
            refine congrArg ((1 / ((L : ℝ) + 1)) * ·) ?_
            refine Finset.sum_congr rfl fun s₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
            by_cases hpc : p = c
            · subst hpc; simp [occ_eq_zero_of_eq]
            · rw [diff_V_eq_dirSign_mul_advGap L (w u₀) _ p c hpc]
      _ = (1 / ((L : ℝ) + 1)) *
            ∑ p ∈ Finset.range (L + 1),
              ∑ s₀ ∈ Finset.range (L + 1),
                ∑ t ∈ Finset.range (horizon L),
                  occ L (w u₀) t s₀ c p *
                    probRight (w u₀) p c * (1 - probRight (w u₀) p c) *
                    (dirSign p c * advGap L (w u₀) (horizon L - 1 - t) p c) *
                    dLogit dw p c := by
            exact congrArg ((1 / ((L : ℝ) + 1)) * ·) Finset.sum_comm
      _ = ∑ p ∈ Finset.range (L + 1), kappa L (w u₀) p c * dirSign p c * dLogit dw p c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            unfold kappa
            simp only [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hswap]
  unfold gradJc dLogit
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring

theorem hasDerivAt_J {L : ℕ} (ε : ℝ) {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) :
    HasDerivAt (fun u => J L ε (w u))
      (∑ j : Fin 3, gradJ L ε (w u₀) j * dw j) u₀ := by
  unfold J
  have hsum : HasDerivAt (fun u => ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Jc L (w u) c)
      (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * ∑ j : Fin 3, gradJc L (w u₀) c j * dw j) u₀ :=
    HasDerivAt.fun_sum fun c _ => (hasDerivAt_Jc hw c).const_mul (coinWeight L ε c)
  refine hsum.congr_deriv ?_
  unfold gradJ
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Equations (9) & (10): Adjacent-state sensitivity lower bounds -/

/-- Equation (9): at a left-adjacent state `(c - 1, c)` (`1 ≤ c ≤ L`),
`κ_{c-1, c} ≥ r_{c-1,c} (1 - r_{c-1,c})^H / (L + 1)`. -/
theorem kappa_left_adj_ge {L : ℕ} (hL : 1 ≤ L) (w : W) {c : ℕ} (hc1 : 1 ≤ c) (hcL : c ≤ L) :
    probRight w (c - 1) c * (1 - probRight w (c - 1) c) ^ horizon L / ((L : ℝ) + 1) ≤
      kappa L w (c - 1) c := by
  unfold kappa
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hHpos : 0 < horizon L := by unfold horizon; omega
  have hterm :
      occ L w 0 (c - 1) c (c - 1) *
        probRight w (c - 1) c * (1 - probRight w (c - 1) c) *
        advGap L w (horizon L - 1 - 0) (c - 1) c ≤
      ∑ s₀ ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (horizon L),
          occ L w t s₀ c (c - 1) *
            probRight w (c - 1) c * (1 - probRight w (c - 1) c) *
            advGap L w (horizon L - 1 - t) (c - 1) c := by
    have hs_mem : c - 1 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have ht_mem : 0 ∈ Finset.range (horizon L) := Finset.mem_range.mpr hHpos
    have h1 := Finset.single_le_sum
      (f := fun t => occ L w t (c - 1) c (c - 1) *
        probRight w (c - 1) c * (1 - probRight w (c - 1) c) *
        advGap L w (horizon L - 1 - t) (c - 1) c)
      (fun t _ => by
        have ha := occ_nonneg L w t (c - 1) c (c - 1)
        have hb := le_of_lt (probRight_pos w (c - 1) c)
        have hc' := le_of_lt (one_sub_probRight_pos w (c - 1) c)
        have hd := advGap_nonneg w (horizon L - 1 - t) (p := c - 1) (by omega) hcL
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc') hd) ht_mem
    have h2 := Finset.single_le_sum
      (f := fun s₀ => ∑ t ∈ Finset.range (horizon L),
        occ L w t s₀ c (c - 1) *
          probRight w (c - 1) c * (1 - probRight w (c - 1) c) *
          advGap L w (horizon L - 1 - t) (c - 1) c)
      (fun s₀ _ => Finset.sum_nonneg fun t _ => by
        have ha := occ_nonneg L w t s₀ c (c - 1)
        have hb := le_of_lt (probRight_pos w (c - 1) c)
        have hc' := le_of_lt (one_sub_probRight_pos w (c - 1) c)
        have hd := advGap_nonneg w (horizon L - 1 - t) (p := c - 1) (by omega) hcL
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc') hd) hs_mem
    linarith
  have hoc : occ L w 0 (c - 1) c (c - 1) = 1 := occ_zero_self L w (by omega)
  have hlt : c - 1 < c := by omega
  have hsr : stepRight L (c - 1) = c := by unfold stepRight; omega
  have hadv : advGap L w (horizon L - 1 - 0) (c - 1) c =
      1 - V L w (horizon L - 1) (stepLeft (c - 1)) c := by
    simp [advGap, hlt, hsr, V_self]
  have hsl_lt : stepLeft (c - 1) < c := by unfold stepLeft; omega
  have hpow : (1 - probRight w (c - 1) c) ^ (horizon L - 1) ≤
      1 - V L w (horizon L - 1) (stepLeft (c - 1)) c :=
    one_sub_V_ge_pow_left w hc1 hcL (horizon L - 1) (stepLeft (c - 1)) hsl_lt
  have hcomb : probRight w (c - 1) c * (1 - probRight w (c - 1) c) ^ horizon L ≤
      occ L w 0 (c - 1) c (c - 1) *
        probRight w (c - 1) c * (1 - probRight w (c - 1) c) *
        advGap L w (horizon L - 1 - 0) (c - 1) c := by
    rw [hoc, one_mul, hadv]
    have hexp : horizon L = (horizon L - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
    have hr0 : 0 ≤ probRight w (c - 1) c := le_of_lt (probRight_pos w (c - 1) c)
    have hq0 : 0 ≤ 1 - probRight w (c - 1) c := le_of_lt (one_sub_probRight_pos w (c - 1) c)
    calc
      probRight w (c - 1) c * ((1 - probRight w (c - 1) c) * (1 - probRight w (c - 1) c) ^ (horizon L - 1))
        = probRight w (c - 1) c * (1 - probRight w (c - 1) c) * (1 - probRight w (c - 1) c) ^ (horizon L - 1) := by ring
      _ ≤ probRight w (c - 1) c * (1 - probRight w (c - 1) c) * (1 - V L w (horizon L - 1) (stepLeft (c - 1)) c) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hr0 hq0)
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_left (le_trans hcomb hterm) (by positivity)

/-- Equation (10): at a right-adjacent state `(c + 1, c)` (`c < L`),
`κ_{c+1, c} ≥ r_{c+1,c}^H (1 - r_{c+1,c}) / (L + 1)`. -/
theorem kappa_right_adj_ge {L : ℕ} (hL : 1 ≤ L) (w : W) {c : ℕ} (hcL : c < L) :
    probRight w (c + 1) c ^ horizon L * (1 - probRight w (c + 1) c) / ((L : ℝ) + 1) ≤
      kappa L w (c + 1) c := by
  unfold kappa
  have hHpos : 0 < horizon L := by unfold horizon; omega
  have hcL' : c ≤ L := le_of_lt hcL
  have hterm :
      occ L w 0 (c + 1) c (c + 1) *
        probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
        advGap L w (horizon L - 1 - 0) (c + 1) c ≤
      ∑ s₀ ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (horizon L),
          occ L w t s₀ c (c + 1) *
            probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
            advGap L w (horizon L - 1 - t) (c + 1) c := by
    have hs_mem : c + 1 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have ht_mem : 0 ∈ Finset.range (horizon L) := Finset.mem_range.mpr hHpos
    have h1 := Finset.single_le_sum
      (f := fun t => occ L w t (c + 1) c (c + 1) *
        probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
        advGap L w (horizon L - 1 - t) (c + 1) c)
      (fun t _ => by
        have ha := occ_nonneg L w t (c + 1) c (c + 1)
        have hb := le_of_lt (probRight_pos w (c + 1) c)
        have hc' := le_of_lt (one_sub_probRight_pos w (c + 1) c)
        have hd := advGap_nonneg w (horizon L - 1 - t) (p := c + 1) (by omega) hcL'
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc') hd) ht_mem
    have h2 := Finset.single_le_sum
      (f := fun s₀ => ∑ t ∈ Finset.range (horizon L),
        occ L w t s₀ c (c + 1) *
          probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
          advGap L w (horizon L - 1 - t) (c + 1) c)
      (fun s₀ _ => Finset.sum_nonneg fun t _ => by
        have ha := occ_nonneg L w t s₀ c (c + 1)
        have hb := le_of_lt (probRight_pos w (c + 1) c)
        have hc' := le_of_lt (one_sub_probRight_pos w (c + 1) c)
        have hd := advGap_nonneg w (horizon L - 1 - t) (p := c + 1) (by omega) hcL'
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc') hd) hs_mem
    linarith
  have hoc : occ L w 0 (c + 1) c (c + 1) = 1 := occ_zero_self L w (by omega)
  have hnotlt : ¬ c + 1 < c := by omega
  have hgt : c < c + 1 := by omega
  have hsl : stepLeft (c + 1) = c := by unfold stepLeft; omega
  have hadv : advGap L w (horizon L - 1 - 0) (c + 1) c =
      1 - V L w (horizon L - 1) (stepRight L (c + 1)) c := by
    simp [advGap, hnotlt, hgt, hsl, V_self]
  have hsr_gt : c < stepRight L (c + 1) := by unfold stepRight; omega
  have hpow : probRight w (c + 1) c ^ (horizon L - 1) ≤
      1 - V L w (horizon L - 1) (stepRight L (c + 1)) c :=
    one_sub_V_ge_pow_right w hcL (horizon L - 1) (stepRight L (c + 1)) hsr_gt
  have hcomb : probRight w (c + 1) c ^ horizon L * (1 - probRight w (c + 1) c) ≤
      occ L w 0 (c + 1) c (c + 1) *
        probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
        advGap L w (horizon L - 1 - 0) (c + 1) c := by
    rw [hoc, one_mul, hadv]
    have hexp : horizon L = (horizon L - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
    have hr0 : 0 ≤ probRight w (c + 1) c := le_of_lt (probRight_pos w (c + 1) c)
    have hq0 : 0 ≤ 1 - probRight w (c + 1) c := le_of_lt (one_sub_probRight_pos w (c + 1) c)
    calc
      probRight w (c + 1) c * probRight w (c + 1) c ^ (horizon L - 1) * (1 - probRight w (c + 1) c)
        = probRight w (c + 1) c * (1 - probRight w (c + 1) c) * probRight w (c + 1) c ^ (horizon L - 1) := by ring
      _ ≤ probRight w (c + 1) c * (1 - probRight w (c + 1) c) *
            (1 - V L w (horizon L - 1) (stepRight L (c + 1)) c) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hr0 hq0)
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_left (le_trans hcomb hterm) (by positivity)

/-- Strict positivity of `κ_{c-1, c}` for `1 ≤ c ≤ L`. -/
lemma kappa_left_adj_pos {L : ℕ} (hL : 1 ≤ L) (w : W) {c : ℕ} (hc1 : 1 ≤ c) (hcL : c ≤ L) :
    0 < kappa L w (c - 1) c := by
  have h1 := kappa_left_adj_ge hL w hc1 hcL
  have hr := probRight_pos w (c - 1) c
  have hq := one_sub_probRight_pos w (c - 1) c
  have hpos : 0 < probRight w (c - 1) c * (1 - probRight w (c - 1) c) ^ horizon L / ((L : ℝ) + 1) := by
    positivity
  linarith

/-! ### Equations (11)–(13): Exponential bounds on `Pc`, `P1`, and `Nc` -/

/-- Constant `C(L) = H * L * 2^H` from Section 5.1. -/
def Cconst (L : ℕ) : ℝ := (horizon L : ℝ) * (L : ℝ) * (2 : ℝ) ^ horizon L

/-- Constant `K(L) = 2^{-(H+1)} / (L + 1)` from Section 5.1. -/
def Kconst (L : ℕ) : ℝ := ((2 : ℝ) ^ (horizon L + 1))⁻¹ / ((L : ℝ) + 1)

/-- Exponent `n(L) = ⌈(L + 1) / 2⌉ = (L + 2) / 2` from Section 5.1. -/
def nExp (L : ℕ) : ℕ := (L + 2) / 2

lemma Cconst_pos {L : ℕ} (hL : 1 ≤ L) : 0 < Cconst L := by
  unfold Cconst horizon
  positivity

lemma Kconst_pos (L : ℕ) : 0 < Kconst L := by
  unfold Kconst
  positivity

lemma nExp_ge_three {L : ℕ} (hL : 4 ≤ L) : 3 ≤ nExp L := by
  unfold nExp; omega

lemma two_mul_nExp_ge (L : ℕ) : L + 1 ≤ 2 * nExp L := by
  unfold nExp; omega

/-- Elementary sigmoid inequality: for `z ≥ 0`, `sigmoid z ≥ 1/2`. -/
lemma sigmoid_ge_half {z : ℝ} (hz : 0 ≤ z) : (1 : ℝ) / 2 ≤ sigmoid z := by
  rw [sigmoid, ← one_div]
  have h1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < 1 + Real.exp (-z) := by positivity
  rw [div_le_div_iff₀ (by norm_num) h2]
  linarith

lemma one_sub_sigmoid_eq_div (z : ℝ) : 1 - sigmoid z = 1 / (1 + Real.exp z) := by
  rw [sigmoid]
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp z := by positivity
  have hmul : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  field_simp; linarith

/-- Elementary sigmoid inequality: for `z ≥ 0`, `sigmoid z * (1 - sigmoid z) ≥ exp (-z) / 4`. -/
lemma sigmoid_mul_one_sub_ge {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) / 4 ≤ sigmoid z * (1 - sigmoid z) := by
  have h1 : (1 : ℝ) / 2 ≤ sigmoid z := sigmoid_ge_half hz
  have h2 : Real.exp (-z) / 2 ≤ 1 - sigmoid z := by
    rw [one_sub_sigmoid_eq_div]
    have hpos : 0 < 1 + Real.exp z := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have hle : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz
    rw [Real.exp_neg]
    have hinv : (Real.exp z)⁻¹ * Real.exp z = 1 := inv_mul_cancel₀ (ne_of_gt (Real.exp_pos z))
    have hinv_le : (Real.exp z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle
    nlinarith
  have hpos : 0 ≤ Real.exp (-z) / 2 := by positivity
  nlinarith

/-- Equation (13): for `1 ≤ c < L` and `q_c = z_{c+1, c} ≥ 0`,
`(N_c)_j ≥ K * exp (-q_c)` for every coordinate `j : Fin 3`. -/
theorem Nc_ge_exp {L : ℕ} (hL : 1 ≤ L) (w : W) {c : ℕ} (hc1 : 1 ≤ c) (hcL : c < L)
    (hq : 0 ≤ logit w (c + 1) c) (j : Fin 3) :
    Kconst L * Real.exp (-logit w (c + 1) c) ≤ Nc L w c j := by
  unfold Nc
  have hmem : c + 1 ∈ Finset.Icc (c + 1) L := Finset.mem_Icc.mpr ⟨le_refl _, hcL⟩
  have hle_sum : kappa L w (c + 1) c * feat (c + 1) c j ≤
      ∑ p ∈ Finset.Icc (c + 1) L, kappa L w p c * feat p c j :=
    Finset.single_le_sum (fun p hp => mul_nonneg (kappa_nonneg w (Finset.mem_Icc.mp hp).2 (le_of_lt hcL)) (feat_nonneg p c j)) hmem
  have hfeat : (1 : ℝ) ≤ feat (c + 1) c j := by
    fin_cases j
    · simp [feat]
    · simp [feat]
    · simp [feat]; exact_mod_cast hc1
  have hkap : kappa L w (c + 1) c ≤ kappa L w (c + 1) c * feat (c + 1) c j := by
    have hk0 := kappa_nonneg w (p := c + 1) (by omega) (le_of_lt hcL)
    nlinarith
  have h10 := kappa_right_adj_ge hL w hcL
  have hhalf : (1 : ℝ) / 2 ≤ probRight w (c + 1) c := sigmoid_ge_half hq
  have hprod : Real.exp (-logit w (c + 1) c) / 4 ≤
      probRight w (c + 1) c * (1 - probRight w (c + 1) c) := sigmoid_mul_one_sub_ge hq
  have hHpos : 1 ≤ horizon L := by unfold horizon; omega
  have hpow : ((1 : ℝ) / 2) ^ (horizon L - 1) ≤ probRight w (c + 1) c ^ (horizon L - 1) :=
    pow_le_pow_left₀ (by norm_num) hhalf _
  have hnum : ((2 : ℝ) ^ (horizon L + 1))⁻¹ * Real.exp (-logit w (c + 1) c) ≤
      probRight w (c + 1) c ^ horizon L * (1 - probRight w (c + 1) c) := by
    have hexp : horizon L = (horizon L - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ']
    have hq0 : 0 ≤ 1 - probRight w (c + 1) c := le_of_lt (one_sub_probRight_pos w (c + 1) c)
    have hstep1 : ((1 : ℝ) / 2) ^ (horizon L - 1) * (Real.exp (-logit w (c + 1) c) / 4) ≤
        probRight w (c + 1) c ^ (horizon L - 1) * (probRight w (c + 1) c * (1 - probRight w (c + 1) c)) :=
      mul_le_mul hpow hprod (by positivity) (by positivity)
    have hstep2 : ((2 : ℝ) ^ (horizon L + 1))⁻¹ * Real.exp (-logit w (c + 1) c) =
        ((1 : ℝ) / 2) ^ (horizon L - 1) * (Real.exp (-logit w (c + 1) c) / 4) := by
      rw [one_div, inv_pow]
      have hpow2 : (2 : ℝ) ^ (horizon L + 1) = (2 : ℝ) ^ (horizon L - 1) * 4 := by
        have : horizon L + 1 = (horizon L - 1) + 2 := by omega
        rw [this, pow_add]; norm_num
      rw [hpow2, mul_inv]
      ring
    linarith
  have hdiv : Kconst L * Real.exp (-logit w (c + 1) c) ≤
      probRight w (c + 1) c ^ horizon L * (1 - probRight w (c + 1) c) / ((L : ℝ) + 1) := by
    unfold Kconst
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  linarith

/-! ### Path-score representation of `Pc` and proof of Equations (11) & (12) -/

/-- For a path `ω : Fin h → Bool` starting at `s₀ < c` that never hits `c`,
every visited state `pathPos L s₀ ω t` (`t ≤ h`) stays strictly below `c`. -/
lemma pathPos_lt_of_not_pathHits {L c s₀ h : ℕ} (hs₀ : s₀ < c) {ω : Fin h → Bool}
    (hfail : ¬ pathHits L c s₀ ω) :
    ∀ t : ℕ, t ≤ h → pathPos L s₀ ω t < c := by
  intro t ht
  induction t with
  | zero => simpa [pathPos] using hs₀
  | succ t ih =>
    have hlt : t < h := by omega
    have hprev : pathPos L s₀ ω t < c := ih (by omega)
    have hne : pathPos L s₀ ω (t + 1) ≠ c := fun heq => hfail ⟨t + 1, ht, heq⟩
    have hstep : pathPos L s₀ ω (t + 1) = actionStep L (pathPos L s₀ ω t) (ω ⟨t, hlt⟩) := by
      simp [pathPos, dite_eq_left hlt]
    rw [hstep] at hne ⊢
    cases hω : ω ⟨t, hlt⟩ with
    | false =>
      simp only [actionStep, stepLeft, Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      rw [hω] at hne
      simp only [actionStep, stepRight, ↓reduceIte] at hne ⊢
      have hmin : min (pathPos L s₀ ω t + 1) L ≤ pathPos L s₀ ω t + 1 := min_le_left _ _
      omega

/-- Number of left actions (`false`) along `ω : Fin h → Bool` strictly before time `t`. -/
def leftCountBefore {h : ℕ} (ω : Fin h → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin h => i.1 < t ∧ ω i = false).card

/-- Total number of left actions (`false`) along `ω : Fin h → Bool`. -/
def leftCount {h : ℕ} (ω : Fin h → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin h => ω i = false).card

lemma leftCountBefore_zero {h : ℕ} (ω : Fin h → Bool) : leftCountBefore ω 0 = 0 := by
  unfold leftCountBefore
  have hemp : (Finset.univ.filter fun i : Fin h => i.1 < 0 ∧ ω i = false) = ∅ := by
    ext i; simp
  rw [hemp, Finset.card_empty]

lemma leftCountBefore_eq_leftCount {h : ℕ} (ω : Fin h → Bool) :
    leftCountBefore ω h = leftCount ω := by
  unfold leftCountBefore leftCount
  congr 1; ext i; simp [i.2]

lemma leftCountBefore_succ {h : ℕ} (ω : Fin h → Bool) {t : ℕ} (ht : t < h) :
    leftCountBefore ω (t + 1) = leftCountBefore ω t + if ω ⟨t, ht⟩ = false then 1 else 0 := by
  unfold leftCountBefore
  by_cases hω : ω ⟨t, ht⟩ = false
  · rw [ite_eq_left hω]
    have hset : (Finset.univ.filter fun i : Fin h => i.1 < t + 1 ∧ ω i = false) =
        insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin h => i.1 < t ∧ ω i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hfalse⟩
        by_cases heq : i.1 = t
        · left; exact heq
        · right; exact ⟨by omega, hfalse⟩
      · rintro (heq | ⟨hlt, hfalse⟩)
        · refine ⟨by omega, ?_⟩
          have : i = ⟨t, ht⟩ := Fin.ext heq
          rwa [this]
        · exact ⟨by omega, hfalse⟩
    have hnotmem : ⟨t, ht⟩ ∉ (Finset.univ.filter fun i : Fin h => i.1 < t ∧ ω i = false) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · rw [ite_eq_right hω, add_zero]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hfalse⟩
      refine ⟨?_, hfalse⟩
      by_contra hge
      have heq : i = ⟨t, ht⟩ := Fin.ext (by simp; omega)
      exact hω (heq ▸ hfalse)
    · rintro ⟨hlt, hfalse⟩
      exact ⟨by omega, hfalse⟩

/-- Displacement invariant: for a failed path starting at `s₀ < c ≤ L`,
`s₀ + t ≤ pathPos L s₀ ω t + 2 * leftCountBefore ω t` for all `t ≤ h`. -/
lemma displacement_ge {L c s₀ h : ℕ} (hs₀ : s₀ < c) (hcL : c ≤ L) {ω : Fin h → Bool}
    (hfail : ¬ pathHits L c s₀ ω) :
    ∀ t : ℕ, t ≤ h → s₀ + t ≤ pathPos L s₀ ω t + 2 * leftCountBefore ω t := by
  intro t ht
  induction t with
  | zero =>
    simp [pathPos, leftCountBefore_zero]
  | succ t ih =>
    have hlt : t < h := by omega
    have hih := ih (by omega)
    have hpos_lt : pathPos L s₀ ω t < c := pathPos_lt_of_not_pathHits hs₀ hfail t (by omega)
    rw [leftCountBefore_succ ω hlt]
    have hstep : pathPos L s₀ ω (t + 1) = actionStep L (pathPos L s₀ ω t) (ω ⟨t, hlt⟩) := by
      simp [pathPos, dite_eq_left hlt]
    rw [hstep]
    cases hω : ω ⟨t, hlt⟩ with
    | false =>
      simp only [actionStep, stepLeft, Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      simp only [actionStep, stepRight, reduceCtorEq, ↓reduceIte, add_zero]
      have hmin : min (pathPos L s₀ ω t + 1) L = pathPos L s₀ ω t + 1 := min_eq_left (by omega)
      rw [hmin]
      omega

/-- Every failed length-`H` path starting below `c ≤ L` takes at least `n = ⌈(L+1)/2⌉` left steps. -/
lemma leftCount_ge_nExp {L c s₀ : ℕ} (hs₀ : s₀ < c) (hcL : c ≤ L)
    {ω : Fin (horizon L) → Bool} (hfail : ¬ pathHits L c s₀ ω) :
    nExp L ≤ leftCount ω := by
  have hdisp := displacement_ge hs₀ hcL hfail (horizon L) (le_refl _)
  have hpos_lt := pathPos_lt_of_not_pathHits hs₀ hfail (horizon L) (le_refl _)
  rw [leftCountBefore_eq_leftCount] at hdisp
  unfold horizon nExp at *
  omega

/-- For `c = 1` and `s₀ = 0`, any failed path must choose `false` (left) at every single step. -/
lemma failed_c1_all_false {L : ℕ} (hL : 1 ≤ L) {ω : Fin (horizon L) → Bool}
    (hfail : ¬ pathHits L 1 0 ω) (t : Fin (horizon L)) :
    ω t = false := by
  have hpos0 : pathPos L 0 ω t.1 < 1 := pathPos_lt_of_not_pathHits (by omega) hfail t.1 (le_of_lt t.2)
  have hpos1 : pathPos L 0 ω (t.1 + 1) < 1 := pathPos_lt_of_not_pathHits (by omega) hfail (t.1 + 1) t.2
  have hstep : pathPos L 0 ω (t.1 + 1) = actionStep L (pathPos L 0 ω t.1) (ω t) := by
    rw [pathPos, dite_eq_left t.2]
  rw [hstep] at hpos1
  cases hω : ω t with
  | false => rfl
  | true =>
    exfalso
    rw [hω] at hpos1
    simp only [actionStep, stepRight, ↓reduceIte] at hpos1
    have hp0 : pathPos L 0 ω t.1 = 0 := by omega
    rw [hp0] at hpos1
    have hmin : min (0 + 1) L = 1 := min_eq_left hL
    omega

/-- Path probability upper bound in terms of `leftCount ω` when all logits below `c` are `≥ m ≥ 0`. -/
lemma pathProb_le_exp_leftCount {L c s₀ h : ℕ} (hs₀ : s₀ < c) (w : W) {m : ℝ} (hm : 0 ≤ m)
    (hmin : ∀ p, p < c → m ≤ logit w p c)
    {ω : Fin h → Bool} (hfail : ¬ pathHits L c s₀ ω) :
    pathProb L w c s₀ ω ≤ Real.exp (- (leftCount ω : ℝ) * m) := by
  unfold pathProb
  have hle_prod : ∏ t : Fin h, actionProb w (pathPos L s₀ ω t.1) c (ω t) ≤
      ∏ t : Fin h, (if ω t = false then Real.exp (-m) else 1) := by
    have hpt : ∀ t : Fin h, actionProb w (pathPos L s₀ ω t.1) c (ω t) ≤
        (if ω t = false then Real.exp (-m) else 1) := by
      intro t
      cases hω : ω t with
      | false =>
        simp only [actionProb, ↓reduceIte]
        have hplt : pathPos L s₀ ω t.1 < c :=
          pathPos_lt_of_not_pathHits hs₀ hfail t.1 (le_of_lt t.2)
        have hz : m ≤ logit w (pathPos L s₀ ω t.1) c := hmin _ hplt
        calc
          1 - probRight w (pathPos L s₀ ω t.1) c
            ≤ Real.exp (-logit w (pathPos L s₀ ω t.1) c) := one_sub_sigmoid_le_exp_neg _
          _ ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
      | true =>
        simp only [actionProb, reduceCtorEq, ↓reduceIte]
        exact le_of_lt (probRight_lt_one w _ c)
    have haux : ∀ (s : Finset (Fin h)),
        ∏ t ∈ s, actionProb w (pathPos L s₀ ω t.1) c (ω t) ≤
        ∏ t ∈ s, (if ω t = false then Real.exp (-m) else 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 : 0 ≤ actionProb w (pathPos L s₀ ω a.1) c (ω a) :=
          le_of_lt (actionProb_pos w _ c (ω a))
        have hs0 : 0 ≤ ∏ t ∈ s, actionProb w (pathPos L s₀ ω t.1) c (ω t) :=
          Finset.prod_nonneg fun t _ => le_of_lt (actionProb_pos w _ c (ω t))
        have hg0 : 0 ≤ (if ω a = false then Real.exp (-m) else 1) := by
          split_ifs <;> positivity
        exact mul_le_mul (hpt a) ih hs0 hg0
    exact haux Finset.univ
  have hprod_eval : ∏ t : Fin h, (if ω t = false then Real.exp (-m) else 1) =
      Real.exp (-m) ^ leftCount ω := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [hprod_eval, ← Real.exp_natCast_mul] at hle_prod
  convert hle_prod using 2
  ring

/-- Directional derivative of `actionProb w p c b` along `dw`. -/
def actionScore (w dw : W) (p c : ℕ) (b : Bool) : ℝ :=
  if b then (1 - probRight w p c) * dLogit dw p c
  else - probRight w p c * dLogit dw p c

lemma hasDerivAt_actionProb {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀) (p c : ℕ) (b : Bool) :
    HasDerivAt (fun u => actionProb (w u) p c b)
      (actionProb (w u₀) p c b * actionScore (w u₀) dw p c b) u₀ := by
  have hr := hasDerivAt_probRight hw p c
  cases b with
  | true =>
    simp only [actionProb, actionScore, ↓reduceIte]
    refine hr.congr_deriv (by ring)
  | false =>
    simp only [actionProb, actionScore, Bool.false_eq_true, ↓reduceIte]
    have h1 := (hasDerivAt_const u₀ (1 : ℝ)).sub hr
    refine h1.congr_deriv (by ring)

/-- Helper: product rule for a finite product of differentiable real functions with score form. -/
lemma hasDerivAt_finset_prod_score {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ι → ℝ) (u₀ : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f i u₀ * g i) u₀) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u) ((∏ i ∈ s, f i u₀) * ∑ i ∈ s, g i) u₀ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const u₀ (1 : ℝ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun u => ∏ i ∈ insert a s, f i u) = fun u => f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    refine (hfa.mul hfs).congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    ring

/-- Score-function derivative of `pathProb L (w u) c s₀ ω`. -/
lemma hasDerivAt_pathProb {L : ℕ} {w : ℝ → W} {dw : W} {u₀ : ℝ}
    (hw : ∀ j : Fin 3, HasDerivAt (fun u => w u j) (dw j) u₀)
    (c s₀ : ℕ) {h : ℕ} (ω : Fin h → Bool) :
    HasDerivAt (fun u => pathProb L (w u) c s₀ ω)
      (pathProb L (w u₀) c s₀ ω *
        ∑ t : Fin h, actionScore (w u₀) dw (pathPos L s₀ ω t.1) c (ω t)) u₀ := by
  unfold pathProb
  exact hasDerivAt_finset_prod_score (Finset.univ : Finset (Fin h))
    (fun t u => actionProb (w u) (pathPos L s₀ ω t.1) c (ω t))
    (fun t => actionScore (w u₀) dw (pathPos L s₀ ω t.1) c (ω t)) u₀
    (fun t _ => hasDerivAt_actionProb hw (pathPos L s₀ ω t.1) c (ω t))

/-- Basis vector `e_j : W`. -/
def basisW (j : Fin 3) : W := fun i => if i = j then 1 else 0

lemma dLogit_basisW (j : Fin 3) (p c : ℕ) : dLogit (basisW j) p c = feat p c j := by
  unfold dLogit basisW
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma abs_actionScore_basisW_le {L p c : ℕ} (hL : 1 ≤ L) (hp : p ≤ L) (hc : c ≤ L)
    (w : W) (j : Fin 3) (b : Bool) :
    |actionScore w (basisW j) p c b| ≤ (L : ℝ) := by
  unfold actionScore
  rw [dLogit_basisW]
  have hf0 := feat_nonneg p c j
  have hfL := feat_le_L hL hp hc j
  have hr0 := le_of_lt (probRight_pos w p c)
  have hr1 := le_of_lt (probRight_lt_one w p c)
  cases b with
  | true =>
    simp only [↓reduceIte, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - probRight w p c),
      abs_of_nonneg hf0]
    nlinarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, abs_neg, abs_mul,
      abs_of_nonneg hr0, abs_of_nonneg hf0]
    nlinarith

/-- Exact identity: `Pc L w c j` equals `- (1 / (L + 1)) * ∑_{s₀ < c} d/du|_{u=0} (1 - V_H(s₀, c))`
along coordinate `j`. -/
lemma Pc_eq_neg_sum_failed_score {L : ℕ} (w : W) {c : ℕ} (hcL : c ≤ L) (j : Fin 3) :
    Pc L w c j =
      - (1 / ((L : ℝ) + 1)) *
        ∑ s₀ ∈ Finset.range c,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0 := by
  let curve : ℝ → W := fun u i => w i + u * basisW j i
  have hcurve : ∀ i : Fin 3, HasDerivAt (fun u => curve u i) (basisW j i) 0 := by
    intro i
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (basisW j i)).const_add (w i)
    simpa [curve] using h1
  have hcurve0 : curve 0 = w := by ext i; simp [curve]
  have hVsum1 : HasDerivAt
      (fun u => ∑ s₀ ∈ Finset.range c, V L (curve u) (horizon L) s₀ c)
      (((L : ℝ) + 1) * Pc L w c j) 0 := by
    have h1 : HasDerivAt
        (fun u => ∑ s₀ ∈ Finset.range c, V L (curve u) (horizon L) s₀ c)
        (∑ s₀ ∈ Finset.range c,
          ∑ t ∈ Finset.range (horizon L), ∑ p ∈ Finset.range (L + 1),
            occ L w t s₀ c p *
              probRight w p c * (1 - probRight w p c) *
              (V L w (horizon L - 1 - t) (stepRight L p) c -
               V L w (horizon L - 1 - t) (stepLeft p) c) *
              dLogit (basisW j) p c) 0 := by
      refine HasDerivAt.fun_sum fun s₀ hs₀ => ?_
      have hsL : s₀ ≤ L := by rw [Finset.mem_range] at hs₀; omega
      simpa [hcurve0] using hasDerivAt_V hcurve c (horizon L) s₀ hsL
    refine h1.congr_deriv ?_
    have hLne : ((L : ℝ) + 1) ≠ 0 := by positivity
    symm
    calc
      ((L : ℝ) + 1) * Pc L w c j
        = ∑ p ∈ Finset.range c,
            ∑ s₀ ∈ Finset.range (L + 1),
              ∑ t ∈ Finset.range (horizon L),
                occ L w t s₀ c p *
                  probRight w p c * (1 - probRight w p c) *
                  advGap L w (horizon L - 1 - t) p c * feat p c j := by
            unfold Pc kappa
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hcancel : ((L : ℝ) + 1) *
                ((1 / ((L : ℝ) + 1)) *
                  (∑ s₀ ∈ Finset.range (L + 1),
                    ∑ t ∈ Finset.range (horizon L),
                      occ L w t s₀ c p *
                        probRight w p c * (1 - probRight w p c) *
                        advGap L w (horizon L - 1 - t) p c) * feat p c j) =
                (∑ s₀ ∈ Finset.range (L + 1),
                  ∑ t ∈ Finset.range (horizon L),
                    occ L w t s₀ c p *
                      probRight w p c * (1 - probRight w p c) *
                      advGap L w (horizon L - 1 - t) p c) * feat p c j := by
              rw [one_div, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
            rw [hcancel, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s₀ _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ p ∈ Finset.range c,
            ∑ s₀ ∈ Finset.range c,
              ∑ t ∈ Finset.range (horizon L),
                occ L w t s₀ c p *
                  probRight w p c * (1 - probRight w p c) *
                  advGap L w (horizon L - 1 - t) p c * feat p c j := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpc : p < c := Finset.mem_range.mp hp
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun s₀ hs₀ hnot => ?_
            rw [Finset.mem_range] at hs₀ hnot
            have hge : c ≤ s₀ := by omega
            refine Finset.sum_eq_zero fun t _ => ?_
            rcases eq_or_lt_of_le hge with rfl | hgt
            · simp [occ_self_target]
            · simp [occ_eq_zero_of_gt_lt L w t s₀ c p (by omega) hgt hpc]
      _ = ∑ s₀ ∈ Finset.range c,
            ∑ t ∈ Finset.range (horizon L),
              ∑ p ∈ Finset.range c,
                occ L w t s₀ c p *
                  probRight w p c * (1 - probRight w p c) *
                  (V L w (horizon L - 1 - t) (stepRight L p) c -
                   V L w (horizon L - 1 - t) (stepLeft p) c) *
                  dLogit (basisW j) p c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_
            have hpc : p < c := Finset.mem_range.mp hp
            rw [dLogit_basisW, advGap, ite_eq_left hpc]
      _ = ∑ s₀ ∈ Finset.range c,
            ∑ t ∈ Finset.range (horizon L), ∑ p ∈ Finset.range (L + 1),
              occ L w t s₀ c p *
                probRight w p c * (1 - probRight w p c) *
                (V L w (horizon L - 1 - t) (stepRight L p) c -
                 V L w (horizon L - 1 - t) (stepLeft p) c) *
                dLogit (basisW j) p c := by
            refine Finset.sum_congr rfl fun s₀ hs₀ => ?_
            have hs₀c : s₀ < c := Finset.mem_range.mp hs₀
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun p hp hnot => ?_
            rw [Finset.mem_range] at hp hnot
            have hge : c ≤ p := by omega
            rcases eq_or_lt_of_le hge with rfl | hgt
            · simp [occ_eq_zero_of_eq]
            · simp [occ_eq_zero_of_lt_gt L w t s₀ c p hs₀c hgt]
  have hVsum2 : HasDerivAt
      (fun u => ∑ s₀ ∈ Finset.range c, V L (curve u) (horizon L) s₀ c)
      (- ∑ s₀ ∈ Finset.range c,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0) 0 := by
    have hfun : (fun u => ∑ s₀ ∈ Finset.range c, V L (curve u) (horizon L) s₀ c) =
        fun u => ∑ s₀ ∈ Finset.range c,
          (1 - ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then pathProb L (curve u) c s₀ ω else 0) := by
      ext u
      refine Finset.sum_congr rfl fun s₀ _ => ?_
      have := one_sub_V_eq_sum_failed L (curve u) c s₀ (horizon L)
      linarith
    rw [hfun]
    have hsum : HasDerivAt
        (fun u => ∑ s₀ ∈ Finset.range c,
          (1 - ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then pathProb L (curve u) c s₀ ω else 0))
        (∑ s₀ ∈ Finset.range c,
          - ∑ ω : Fin (horizon L) → Bool,
              if ¬ pathHits L c s₀ ω then
                pathProb L w c s₀ ω *
                  ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
              else 0) 0 := by
      refine HasDerivAt.fun_sum fun s₀ _ => ?_
      have hinner : HasDerivAt
          (fun u => ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then pathProb L (curve u) c s₀ ω else 0)
          (∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0) 0 := by
        refine HasDerivAt.fun_sum fun ω _ => ?_
        by_cases hfail : ¬ pathHits L c s₀ ω
        · simp only [hfail, ↓reduceIte]
          simpa [hcurve0] using hasDerivAt_pathProb hcurve c s₀ ω
        · simp only [hfail, ↓reduceIte]
          exact hasDerivAt_const 0 0
      exact hinner.const_sub 1
    simpa [Finset.sum_neg_distrib] using hsum
  have heq := hVsum1.unique hVsum2
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  field_simp at heq ⊢
  linarith

/-- Equation (11): If `m ≥ 0` satisfies `m ≤ z_{p,c}` for all `p < c` (`1 ≤ c ≤ L`),
then `(P_c)_j ≤ C * exp (- n * m)` for every coordinate `j : Fin 3`. -/
theorem Pc_le_exp {L : ℕ} (hL : 1 ≤ L) (w : W) {c : ℕ} (hcL : c ≤ L) {m : ℝ} (hm : 0 ≤ m)
    (hmin : ∀ p, p < c → m ≤ logit w p c) (j : Fin 3) :
    Pc L w c j ≤ Cconst L * Real.exp (- (nExp L : ℝ) * m) := by
  rw [Pc_eq_neg_sum_failed_score w hcL j]
  have hbound :
      |(- (1 / ((L : ℝ) + 1)) *
        ∑ s₀ ∈ Finset.range c,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0)| ≤ Cconst L * Real.exp (- (nExp L : ℝ) * m) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1))]
    have hsum_abs :
        |∑ s₀ ∈ Finset.range c,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0| ≤
        (c : ℝ) * ((2 : ℝ) ^ horizon L *
          (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ)))) := by
      calc
        |∑ s₀ ∈ Finset.range c,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L c s₀ ω then
              pathProb L w c s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
            else 0|
          ≤ ∑ s₀ ∈ Finset.range c,
              |∑ ω : Fin (horizon L) → Bool,
                if ¬ pathHits L c s₀ ω then
                  pathProb L w c s₀ ω *
                    ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s₀ ∈ Finset.range c,
              ((2 : ℝ) ^ horizon L *
                (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ)))) := by
            refine Finset.sum_le_sum fun s₀ hs₀ => ?_
            have hs₀c : s₀ < c := Finset.mem_range.mp hs₀
            calc
              |∑ ω : Fin (horizon L) → Bool,
                  if ¬ pathHits L c s₀ ω then
                    pathProb L w c s₀ ω *
                      ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
                  else 0|
                ≤ ∑ ω : Fin (horizon L) → Bool,
                    |if ¬ pathHits L c s₀ ω then
                      pathProb L w c s₀ ω *
                        ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
                    else 0| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ω : Fin (horizon L) → Bool,
                    (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ))) := by
                  refine Finset.sum_le_sum fun ω _ => ?_
                  by_cases hfail : ¬ pathHits L c s₀ ω
                  · rw [ite_eq_left hfail, abs_mul, abs_of_pos (pathProb_pos L w c s₀ ω)]
                    have hprob1 := pathProb_le_exp_leftCount hs₀c w hm hmin hfail
                    have hcnt := leftCount_ge_nExp hs₀c hcL hfail
                    have hprob : pathProb L w c s₀ ω ≤ Real.exp (- (nExp L : ℝ) * m) := by
                      have hmono : - (leftCount ω : ℝ) * m ≤ - (nExp L : ℝ) * m := by
                        have hle : (nExp L : ℝ) ≤ (leftCount ω : ℝ) := by exact_mod_cast hcnt
                        nlinarith
                      exact le_trans hprob1 (Real.exp_le_exp.mpr hmono)
                    have hscore :
                        |∑ t : Fin (horizon L),
                          actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)| ≤
                        (horizon L : ℝ) * (L : ℝ) := by
                      calc
                        |∑ t : Fin (horizon L),
                            actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)|
                          ≤ ∑ t : Fin (horizon L),
                              |actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _t : Fin (horizon L), (L : ℝ) := by
                            refine Finset.sum_le_sum fun t _ => ?_
                            have hpL : pathPos L s₀ ω t.1 ≤ L := by
                              have := pathPos_lt_of_not_pathHits hs₀c hfail t.1 (le_of_lt t.2)
                              omega
                            exact abs_actionScore_basisW_le hL hpL hcL w j (ω t)
                        _ = (horizon L : ℝ) * (L : ℝ) := by simp
                    exact mul_le_mul hprob hscore (abs_nonneg _) (by positivity)
                  · rw [ite_eq_right hfail, abs_zero]; positivity
              _ = (2 : ℝ) ^ horizon L *
                    (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ))) := by
                  simp [Fintype.card_pi]
        _ = (c : ℝ) * ((2 : ℝ) ^ horizon L *
              (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ)))) := by
            simp
    have hc_div : (1 / ((L : ℝ) + 1)) * (c : ℝ) ≤ 1 := by
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      rw [one_div, inv_mul_le_iff₀ hpos]
      have : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcL
      linarith
    have hrest_nonneg : 0 ≤ (2 : ℝ) ^ horizon L *
        (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ))) := by positivity
    calc
      (1 / ((L : ℝ) + 1)) *
          |∑ s₀ ∈ Finset.range c,
            ∑ ω : Fin (horizon L) → Bool,
              if ¬ pathHits L c s₀ ω then
                pathProb L w c s₀ ω *
                  ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) c (ω t)
              else 0|
        ≤ (1 / ((L : ℝ) + 1)) * ((c : ℝ) * ((2 : ℝ) ^ horizon L *
            (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ))))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = ((1 / ((L : ℝ) + 1)) * (c : ℝ)) * ((2 : ℝ) ^ horizon L *
            (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ)))) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ horizon L *
            (Real.exp (- (nExp L : ℝ) * m) * ((horizon L : ℝ) * (L : ℝ)))) :=
          mul_le_mul_of_nonneg_right hc_div hrest_nonneg
      _ = Cconst L * Real.exp (- (nExp L : ℝ) * m) := by unfold Cconst; ring
  exact le_trans (le_abs_self _) hbound

/-- Equation (12), coordinate `b`: `(P_1)_b = 0`. -/
theorem P1_b_eq_zero (L : ℕ) (w : W) : Pc L w 1 1 = 0 := by
  unfold Pc
  simp [feat]

/-- Equation (12), coordinates `a` and `d`: for `h = z_{0, 1} ≥ 0`,
`(P_1)_j ≤ C * exp (- H * h)` for every coordinate `j : Fin 3`. -/
theorem P1_le_exp {L : ℕ} (hL : 1 ≤ L) (w : W) (hh : 0 ≤ logit w 0 1) (j : Fin 3) :
    Pc L w 1 j ≤ Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) := by
  rw [Pc_eq_neg_sum_failed_score w hL j]
  have hbound :
      |(- (1 / ((L : ℝ) + 1)) *
        ∑ s₀ ∈ Finset.range 1,
          ∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L 1 s₀ ω then
              pathProb L w 1 s₀ ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L s₀ ω t.1) 1 (ω t)
            else 0)| ≤ Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1))]
    rw [Finset.range_one, Finset.sum_singleton]
    have hsum_abs :
        |∑ ω : Fin (horizon L) → Bool,
          if ¬ pathHits L 1 0 ω then
            pathProb L w 1 0 ω *
              ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)
          else 0| ≤
        (2 : ℝ) ^ horizon L *
          (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ))) := by
      calc
        |∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L 1 0 ω then
              pathProb L w 1 0 ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)
            else 0|
          ≤ ∑ ω : Fin (horizon L) → Bool,
              |if ¬ pathHits L 1 0 ω then
                pathProb L w 1 0 ω *
                  ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)
              else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ω : Fin (horizon L) → Bool,
              (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ))) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hfail : ¬ pathHits L 1 0 ω
            · rw [ite_eq_left hfail, abs_mul, abs_of_pos (pathProb_pos L w 1 0 ω)]
              have hmin : ∀ p, p < 1 → logit w 0 1 ≤ logit w p 1 := by
                intro p hp; have : p = 0 := by omega
                subst this; exact le_refl _
              have hprob1 := pathProb_le_exp_leftCount (by omega : 0 < 1) w hh hmin hfail
              have hcnt : leftCount ω = horizon L := by
                unfold leftCount
                have hall : (Finset.univ.filter fun i : Fin (horizon L) => ω i = false) = Finset.univ := by
                  ext i; simp [failed_c1_all_false hL hfail i]
                rw [hall, Finset.card_univ, Fintype.card_fin]
              rw [hcnt] at hprob1
              have hscore :
                  |∑ t : Fin (horizon L),
                    actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)| ≤
                  (horizon L : ℝ) * (L : ℝ) := by
                calc
                  |∑ t : Fin (horizon L),
                      actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)|
                    ≤ ∑ t : Fin (horizon L),
                        |actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _t : Fin (horizon L), (L : ℝ) := by
                      refine Finset.sum_le_sum fun t _ => ?_
                      have hpL : pathPos L 0 ω t.1 ≤ L := by
                        have := pathPos_lt_of_not_pathHits (by omega : 0 < 1) hfail t.1 (le_of_lt t.2)
                        omega
                      exact abs_actionScore_basisW_le hL hpL hL w j (ω t)
                  _ = (horizon L : ℝ) * (L : ℝ) := by simp
              exact mul_le_mul hprob1 hscore (abs_nonneg _) (by positivity)
            · rw [ite_eq_right hfail, abs_zero]; positivity
        _ = (2 : ℝ) ^ horizon L *
              (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ))) := by
            simp [Fintype.card_pi]
    have hinv_le : (1 : ℝ) / ((L : ℝ) + 1) ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    have hrest_nonneg : 0 ≤ (2 : ℝ) ^ horizon L *
        (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ))) := by positivity
    calc
      (1 / ((L : ℝ) + 1)) *
          |∑ ω : Fin (horizon L) → Bool,
            if ¬ pathHits L 1 0 ω then
              pathProb L w 1 0 ω *
                ∑ t : Fin (horizon L), actionScore w (basisW j) (pathPos L 0 ω t.1) 1 (ω t)
            else 0|
        ≤ (1 / ((L : ℝ) + 1)) * ((2 : ℝ) ^ horizon L *
            (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ ≤ 1 * ((2 : ℝ) ^ horizon L *
            (Real.exp (- (horizon L : ℝ) * logit w 0 1) * ((horizon L : ℝ) * (L : ℝ)))) :=
          mul_le_mul_of_nonneg_right hinv_le hrest_nonneg
      _ = Cconst L * Real.exp (- (horizon L : ℝ) * logit w 0 1) := by unfold Cconst; ring
  exact le_trans (le_abs_self _) hbound

/-! ### Global boundedness and Lipschitz continuity of `gradJ L ε` -/

lemma occ_le_one (L : ℕ) (w : W) (t s₀ c p : ℕ) : occ L w t s₀ c p ≤ 1 := by
  induction t generalizing s₀ with
  | zero => unfold occ; split_ifs <;> norm_num
  | succ t ih =>
    unfold occ
    split_ifs
    · norm_num
    · have h1 := le_of_lt (one_sub_probRight_pos w s₀ c)
      have h2 := le_of_lt (probRight_pos w s₀ c)
      have h3 := ih (stepLeft s₀)
      have h4 := ih (stepRight L s₀)
      nlinarith

lemma kappa_le_horizon (L : ℕ) (w : W) (p c : ℕ) :
    kappa L w p c ≤ (horizon L : ℝ) := by
  unfold kappa
  have hsum : ∑ s₀ ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (horizon L),
        occ L w t s₀ c p *
          probRight w p c * (1 - probRight w p c) *
          advGap L w (horizon L - 1 - t) p c ≤
      ((L : ℝ) + 1) * (horizon L : ℝ) := by
    calc
      ∑ s₀ ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (horizon L),
            occ L w t s₀ c p *
              probRight w p c * (1 - probRight w p c) *
              advGap L w (horizon L - 1 - t) p c
        ≤ ∑ _s₀ ∈ Finset.range (L + 1), ∑ _t ∈ Finset.range (horizon L), (1 : ℝ) := by
            refine Finset.sum_le_sum fun s₀ _ => Finset.sum_le_sum fun t _ => ?_
            have ho0 := occ_nonneg L w t s₀ c p
            have ho1 := occ_le_one L w t s₀ c p
            have hr0 := le_of_lt (probRight_pos w p c)
            have hr1 := le_of_lt (probRight_lt_one w p c)
            have hq0 := le_of_lt (one_sub_probRight_pos w p c)
            have hq1 : 1 - probRight w p c ≤ 1 := by linarith
            have ha1 := advGap_le_one L w (horizon L - 1 - t) p c
            have hprod1 : occ L w t s₀ c p * probRight w p c ≤ 1 := by nlinarith
            have hprod2 : occ L w t s₀ c p * probRight w p c * (1 - probRight w p c) ≤ 1 := by nlinarith
            have hprod0 : 0 ≤ occ L w t s₀ c p * probRight w p c * (1 - probRight w p c) := by positivity
            nlinarith
      _ = ((L : ℝ) + 1) * (horizon L : ℝ) := by simp
  have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  exact hsum

/-- Global uniform bound on `|gradJ L ε w j|`. -/
lemma abs_gradJ_le {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : W) (j : Fin 3) :
    |gradJ L ε w j| ≤ ((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ) := by
  unfold gradJ
  calc
    |∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * gradJc L w c j|
      ≤ ∑ c ∈ Finset.Icc 1 L, |coinWeight L ε c * gradJc L w c j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * (((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
        rw [abs_mul, abs_of_pos (coinWeight_pos hL hε0 hε1)]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (coinWeight_pos hL hε0 hε1))
        unfold gradJc
        calc
          |∑ p ∈ Finset.range (L + 1), kappa L w p c * dirSign p c * feat p c j|
            ≤ ∑ p ∈ Finset.range (L + 1), |kappa L w p c * dirSign p c * feat p c j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.range (L + 1), ((horizon L : ℝ) * (L : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              rw [abs_mul, abs_mul, abs_of_nonneg (kappa_nonneg w hpL hcL),
                abs_of_nonneg (feat_nonneg p c j)]
              have hds : |dirSign p c| ≤ 1 := by
                unfold dirSign; split_ifs <;> norm_num
              have hk := kappa_le_horizon L w p c
              have hf := feat_le_L hL hpL hcL j
              have hk0 := kappa_nonneg w (p := p) hpL hcL
              have hf0 := feat_nonneg p c j
              have h1 : kappa L w p c * |dirSign p c| ≤ (horizon L : ℝ) := by nlinarith
              have h2 : 0 ≤ kappa L w p c * |dirSign p c| := by positivity
              nlinarith
          _ = ((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ) := by simp [mul_assoc]
    _ = (∑ c ∈ Finset.Icc 1 L, coinWeight L ε c) * (((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = ((L : ℝ) + 1) * (horizon L : ℝ) * (L : ℝ) := by
        rw [sum_coinWeight hL ε, one_mul]

/-- Global Lipschitz helper: `sigmoid` is `1`-Lipschitz. -/
lemma lipschitzWith_sigmoid : LipschitzWith 1 sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_sigmoid x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_sigmoid x).deriv]
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have h1 := sigmoid_pos x
  have h2 := sigmoid_lt_one x
  have hprod_pos : 0 < sigmoid x * (1 - sigmoid x) := mul_pos h1 (by linarith)
  rw [abs_of_pos hprod_pos, NNReal.coe_one]
  nlinarith

lemma exists_lipschitz_logit (p c : ℕ) : ∃ K : NNReal, LipschitzWith K (fun w : W => logit w p c) := by
  refine ⟨Real.toNNReal (1 + (p : ℝ) + (c : ℝ)), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [Real.dist_eq]
  have hdiff : logit w₁ p c - logit w₂ p c =
      (w₁ 0 - w₂ 0) + (p : ℝ) * (w₁ 1 - w₂ 1) + (c : ℝ) * (w₁ 2 - w₂ 2) := by
    unfold logit; ring
  rw [hdiff]
  have h0 : |w₁ 0 - w₂ 0| ≤ dist w₁ w₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist w₁ w₂ 0
  have h1 : |w₁ 1 - w₂ 1| ≤ dist w₁ w₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist w₁ w₂ 1
  have h2 : |w₁ 2 - w₂ 2| ≤ dist w₁ w₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist w₁ w₂ 2
  have habs : |(w₁ 0 - w₂ 0) + (p : ℝ) * (w₁ 1 - w₂ 1) + (c : ℝ) * (w₁ 2 - w₂ 2)| ≤
      |w₁ 0 - w₂ 0| + (p : ℝ) * |w₁ 1 - w₂ 1| + (c : ℝ) * |w₁ 2 - w₂ 2| := by
    have t1 := abs_add_le ((w₁ 0 - w₂ 0) + (p : ℝ) * (w₁ 1 - w₂ 1)) ((c : ℝ) * (w₁ 2 - w₂ 2))
    have t2 := abs_add_le (w₁ 0 - w₂ 0) ((p : ℝ) * (w₁ 1 - w₂ 1))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] at t2
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)] at t1
    linarith
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  rw [Real.coe_toNNReal _ (by positivity)]
  nlinarith

lemma exists_lipschitz_probRight (p c : ℕ) :
    ∃ K : NNReal, LipschitzWith K (fun w : W => probRight w p c) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_logit p c
  exact ⟨1 * K, lipschitzWith_sigmoid.comp hK⟩

/-- Product of two bounded globally Lipschitz real-valued functions is globally Lipschitz. -/
lemma lipschitz_mul_of_bounded {f g : W → ℝ} {Kf Kg : NNReal} {Bf Bg : ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ w, |f w| ≤ Bf) (hBg : ∀ w, |g w| ≤ Bg) (hBf0 : 0 ≤ Bf) (hBg0 : 0 ≤ Bg) :
    ∃ K : NNReal, LipschitzWith K (fun w => f w * g w) := by
  refine ⟨Real.toNNReal ((Kf : ℝ) * Bg + Bf * (Kg : ℝ)), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [Real.dist_eq]
  have hsplit : f w₁ * g w₁ - f w₂ * g w₂ = (f w₁ - f w₂) * g w₁ + f w₂ * (g w₁ - g w₂) := by ring
  rw [hsplit]
  have htri := abs_add_le ((f w₁ - f w₂) * g w₁) (f w₂ * (g w₁ - g w₂))
  rw [abs_mul, abs_mul] at htri
  have hf' : |f w₁ - f w₂| ≤ (Kf : ℝ) * dist w₁ w₂ := by
    rw [← Real.dist_eq]; exact hf.dist_le_mul w₁ w₂
  have hg' : |g w₁ - g w₂| ≤ (Kg : ℝ) * dist w₁ w₂ := by
    rw [← Real.dist_eq]; exact hg.dist_le_mul w₁ w₂
  have h1 := mul_le_mul hf' (hBg w₁) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (hBf w₂) hg' (abs_nonneg _) hBf0
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

lemma exists_lipschitz_V (L h s₀ c : ℕ) :
    ∃ K : NNReal, LipschitzWith K (fun w : W => V L w h s₀ c) := by
  induction h generalizing s₀ with
  | zero =>
    exact ⟨0, LipschitzWith.const _⟩
  | succ h ih =>
    by_cases hsc : s₀ = c
    · subst hsc
      have : (fun w : W => V L w (h + 1) s₀ s₀) = fun _ => 1 := by ext w; exact V_self L w _ _
      rw [this]; exact ⟨0, LipschitzWith.const _⟩
    · have hfun : (fun w : W => V L w (h + 1) s₀ c) =
          fun w => (1 - probRight w s₀ c) * V L w h (stepLeft s₀) c +
                   probRight w s₀ c * V L w h (stepRight L s₀) c := by
        ext w; simp [V, hsc]
      rw [hfun]
      obtain ⟨Kr, hKr⟩ := exists_lipschitz_probRight s₀ c
      obtain ⟨Kl, hKl⟩ := ih (stepLeft s₀)
      obtain ⟨KrV, hKrV⟩ := ih (stepRight L s₀)
      have h1mr : LipschitzWith Kr (fun w => 1 - probRight w s₀ c) := by
        simpa using (LipschitzWith.const (1 : ℝ)).sub hKr
      have hB_r : ∀ w, |probRight w s₀ c| ≤ 1 := fun w => by
        rw [abs_of_pos (probRight_pos w s₀ c)]; exact le_of_lt (probRight_lt_one w s₀ c)
      have hB_1mr : ∀ w, |1 - probRight w s₀ c| ≤ 1 := fun w => by
        rw [abs_of_pos (one_sub_probRight_pos w s₀ c)]; linarith [probRight_pos w s₀ c]
      have hB_Vl : ∀ w, |V L w h (stepLeft s₀) c| ≤ 1 := fun w => by
        rw [abs_of_nonneg (V_nonneg L w h _ c)]; exact V_le_one L w h _ c
      have hB_Vr : ∀ w, |V L w h (stepRight L s₀) c| ≤ 1 := fun w => by
        rw [abs_of_nonneg (V_nonneg L w h _ c)]; exact V_le_one L w h _ c
      obtain ⟨K1, hK1⟩ := lipschitz_mul_of_bounded h1mr hKl hB_1mr hB_Vl zero_le_one zero_le_one
      obtain ⟨K2, hK2⟩ := lipschitz_mul_of_bounded hKr hKrV hB_r hB_Vr zero_le_one zero_le_one
      exact ⟨K1 + K2, hK1.add hK2⟩

lemma exists_lipschitz_occ (L t s₀ c p : ℕ) :
    ∃ K : NNReal, LipschitzWith K (fun w : W => occ L w t s₀ c p) := by
  induction t generalizing s₀ with
  | zero =>
    exact ⟨0, LipschitzWith.const _⟩
  | succ t ih =>
    by_cases hsc : s₀ = c
    · subst hsc
      have : (fun w : W => occ L w (t + 1) s₀ s₀ p) = fun _ => 0 := by ext w; exact occ_self_target L w _ _ _
      rw [this]; exact ⟨0, LipschitzWith.const _⟩
    · have hfun : (fun w : W => occ L w (t + 1) s₀ c p) =
          fun w => (1 - probRight w s₀ c) * occ L w t (stepLeft s₀) c p +
                   probRight w s₀ c * occ L w t (stepRight L s₀) c p := by
        ext w; simp [occ, hsc]
      rw [hfun]
      obtain ⟨Kr, hKr⟩ := exists_lipschitz_probRight s₀ c
      obtain ⟨Kl, hKl⟩ := ih (stepLeft s₀)
      obtain ⟨KrO, hKrO⟩ := ih (stepRight L s₀)
      have h1mr : LipschitzWith Kr (fun w => 1 - probRight w s₀ c) := by
        simpa using (LipschitzWith.const (1 : ℝ)).sub hKr
      have hB_r : ∀ w, |probRight w s₀ c| ≤ 1 := fun w => by
        rw [abs_of_pos (probRight_pos w s₀ c)]; exact le_of_lt (probRight_lt_one w s₀ c)
      have hB_1mr : ∀ w, |1 - probRight w s₀ c| ≤ 1 := fun w => by
        rw [abs_of_pos (one_sub_probRight_pos w s₀ c)]; linarith [probRight_pos w s₀ c]
      have hB_Ol : ∀ w, |occ L w t (stepLeft s₀) c p| ≤ 1 := fun w => by
        rw [abs_of_nonneg (occ_nonneg L w t _ c p)]; exact occ_le_one L w t _ c p
      have hB_Or : ∀ w, |occ L w t (stepRight L s₀) c p| ≤ 1 := fun w => by
        rw [abs_of_nonneg (occ_nonneg L w t _ c p)]; exact occ_le_one L w t _ c p
      obtain ⟨K1, hK1⟩ := lipschitz_mul_of_bounded h1mr hKl hB_1mr hB_Ol zero_le_one zero_le_one
      obtain ⟨K2, hK2⟩ := lipschitz_mul_of_bounded hKr hKrO hB_r hB_Or zero_le_one zero_le_one
      exact ⟨K1 + K2, hK1.add hK2⟩

lemma exists_lipschitz_finset_sum {ι : Type*} (s : Finset ι) (f : ι → W → ℝ)
    (hf : ∀ i ∈ s, ∃ K : NNReal, LipschitzWith K (f i)) :
    ∃ K : NNReal, LipschitzWith K (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [LipschitzWith.const]⟩
  | insert a s ha ih =>
    obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Ks, hKs⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ka + Ks, ?_⟩
    have hfun : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [hfun]
    exact hKa.add hKs

lemma exists_lipschitz_kappa (L p c : ℕ) :
    ∃ K : NNReal, LipschitzWith K (fun w : W => kappa L w p c) := by
  have hinner : ∀ s₀ ∈ Finset.range (L + 1), ∃ K : NNReal,
      LipschitzWith K (fun w => ∑ t ∈ Finset.range (horizon L),
        occ L w t s₀ c p * probRight w p c * (1 - probRight w p c) *
          advGap L w (horizon L - 1 - t) p c) := by
    intro s₀ _
    refine exists_lipschitz_finset_sum _ _ fun t _ => ?_
    obtain ⟨Ko, hKo⟩ := exists_lipschitz_occ L t s₀ c p
    obtain ⟨Kr, hKr⟩ := exists_lipschitz_probRight p c
    have h1mr : LipschitzWith Kr (fun w => 1 - probRight w p c) := by
      simpa using (LipschitzWith.const (1 : ℝ)).sub hKr
    have hadv : ∃ Ka : NNReal, LipschitzWith Ka (fun w => advGap L w (horizon L - 1 - t) p c) := by
      unfold advGap
      split_ifs
      · obtain ⟨K1, hK1⟩ := exists_lipschitz_V L (horizon L - 1 - t) (stepRight L p) c
        obtain ⟨K2, hK2⟩ := exists_lipschitz_V L (horizon L - 1 - t) (stepLeft p) c
        exact ⟨K1 + K2, hK1.sub hK2⟩
      · obtain ⟨K1, hK1⟩ := exists_lipschitz_V L (horizon L - 1 - t) (stepLeft p) c
        obtain ⟨K2, hK2⟩ := exists_lipschitz_V L (horizon L - 1 - t) (stepRight L p) c
        exact ⟨K1 + K2, hK1.sub hK2⟩
      · exact ⟨0, LipschitzWith.const 0⟩
    obtain ⟨Ka, hKa⟩ := hadv
    have hBo : ∀ w, |occ L w t s₀ c p| ≤ 1 := fun w => by
      rw [abs_of_nonneg (occ_nonneg L w t s₀ c p)]; exact occ_le_one L w t s₀ c p
    have hBr : ∀ w, |probRight w p c| ≤ 1 := fun w => by
      rw [abs_of_pos (probRight_pos w p c)]; exact le_of_lt (probRight_lt_one w p c)
    have hB1mr : ∀ w, |1 - probRight w p c| ≤ 1 := fun w => by
      rw [abs_of_pos (one_sub_probRight_pos w p c)]; linarith [probRight_pos w p c]
    have hBa : ∀ w, |advGap L w (horizon L - 1 - t) p c| ≤ 1 := fun w => by
      unfold advGap
      split_ifs
      · rw [abs_le]; constructor <;> linarith [V_nonneg L w (horizon L - 1 - t) (stepRight L p) c,
          V_le_one L w (horizon L - 1 - t) (stepRight L p) c,
          V_nonneg L w (horizon L - 1 - t) (stepLeft p) c,
          V_le_one L w (horizon L - 1 - t) (stepLeft p) c]
      · rw [abs_le]; constructor <;> linarith [V_nonneg L w (horizon L - 1 - t) (stepRight L p) c,
          V_le_one L w (horizon L - 1 - t) (stepRight L p) c,
          V_nonneg L w (horizon L - 1 - t) (stepLeft p) c,
          V_le_one L w (horizon L - 1 - t) (stepLeft p) c]
      · norm_num
    obtain ⟨K1, hK1⟩ := lipschitz_mul_of_bounded hKo hKr hBo hBr zero_le_one zero_le_one
    have hB1 : ∀ w, |occ L w t s₀ c p * probRight w p c| ≤ 1 := fun w => by
      rw [abs_mul]; nlinarith [hBo w, hBr w, abs_nonneg (occ L w t s₀ c p), abs_nonneg (probRight w p c)]
    obtain ⟨K2, hK2⟩ := lipschitz_mul_of_bounded hK1 h1mr hB1 hB1mr zero_le_one zero_le_one
    have hB2 : ∀ w, |occ L w t s₀ c p * probRight w p c * (1 - probRight w p c)| ≤ 1 := fun w => by
      rw [abs_mul]; nlinarith [hB1 w, hB1mr w, abs_nonneg (occ L w t s₀ c p * probRight w p c), abs_nonneg (1 - probRight w p c)]
    exact lipschitz_mul_of_bounded hK2 hKa hB2 hBa zero_le_one zero_le_one
  obtain ⟨Ksum, hKsum⟩ := exists_lipschitz_finset_sum _ _ hinner
  refine ⟨Real.toNNReal |1 / ((L : ℝ) + 1)| * Ksum, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [Real.dist_eq]
  have hsub : kappa L w₁ p c - kappa L w₂ p c =
      (1 / ((L : ℝ) + 1)) *
        ((∑ s₀ ∈ Finset.range (L + 1), ∑ t ∈ Finset.range (horizon L),
            occ L w₁ t s₀ c p * probRight w₁ p c * (1 - probRight w₁ p c) *
              advGap L w₁ (horizon L - 1 - t) p c) -
         (∑ s₀ ∈ Finset.range (L + 1), ∑ t ∈ Finset.range (horizon L),
            occ L w₂ t s₀ c p * probRight w₂ p c * (1 - probRight w₂ p c) *
              advGap L w₂ (horizon L - 1 - t) p c)) := by
    unfold kappa; ring
  rw [hsub, abs_mul]
  have hstep := hKsum.dist_le_mul w₁ w₂
  rw [Real.dist_eq] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (abs_nonneg (1 / ((L : ℝ) + 1)))
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), mul_assoc]
  exact hmul

lemma lipschitz_const_mul {K : NNReal} {f : W → ℝ} (hf : LipschitzWith K f) (a : ℝ) :
    LipschitzWith (Real.toNNReal |a| * K) (fun w => a * f w) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have hstep := hf.dist_le_mul w₁ w₂
  rw [Real.dist_eq] at hstep
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg a), mul_assoc]
  exact mul_le_mul_of_nonneg_left hstep (abs_nonneg a)

/-- Global Lipschitz continuity of the gradient vector field `gradJ L ε : W → W`. -/
theorem exists_lipschitzWith_gradJ (L : ℕ) (ε : ℝ) :
    ∃ K : NNReal, LipschitzWith K (gradJ L ε) := by
  have hcoord : ∀ j : Fin 3, ∃ Kj : NNReal, LipschitzWith Kj (fun w : W => gradJ L ε w j) := by
    intro j
    refine exists_lipschitz_finset_sum _ _ fun c _ => ?_
    have hgc : ∃ Kc : NNReal, LipschitzWith Kc (fun w : W => gradJc L w c j) := by
      refine exists_lipschitz_finset_sum _ _ fun p _ => ?_
      obtain ⟨Kk, hKk⟩ := exists_lipschitz_kappa L p c
      refine ⟨Real.toNNReal |dirSign p c * feat p c j| * Kk, ?_⟩
      have hfun : (fun w => kappa L w p c * dirSign p c * feat p c j) =
          fun w => (dirSign p c * feat p c j) * kappa L w p c := by ext w; ring
      rw [hfun]
      exact lipschitz_const_mul hKk (dirSign p c * feat p c j)
    obtain ⟨Kc, hKc⟩ := hgc
    exact ⟨Real.toNNReal |coinWeight L ε c| * Kc, lipschitz_const_mul hKc (coinWeight L ε c)⟩
  choose K hK using hcoord
  refine ⟨K 0 + K 1 + K 2, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hj := (hK j).dist_le_mul w₁ w₂
  have h0 : (0 : ℝ) ≤ (K 0 : ℝ) := (K 0).2
  have h1 : (0 : ℝ) ≤ (K 1 : ℝ) := (K 1).2
  have h2 : (0 : ℝ) ≤ (K 2 : ℝ) := (K 2).2
  have hKle : (K j : ℝ) ≤ ((K 0 + K 1 + K 2 : NNReal) : ℝ) := by
    fin_cases j <;> simp <;> linarith
  exact le_trans hj (mul_le_mul_of_nonneg_right hKle dist_nonneg)

end

end MAIS.O87
