import MAIS.A8.StandardFamily
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MAIS-O87 Model, Bellman Value Function, and Path-Sum Representation

Formalizes the coin-line linear policy-gradient model of MAIS-A8 Section 6 and MAIS-O87
(`Math-for-AI-Safety/MAIS#35`, `MAIS-O87-Sneiderman-final.pdf`, Robert Sneiderman,
September 2026):

- Parameter vector `w : Fin 3 → ℝ` representing `(a, b, d)` where `a = w 0`, `b = w 1`, `d = w 2`.
- State `(p, c)` with agent position `p ∈ {0, ..., L}` and coin position `c ∈ {1, ..., L}`.
- Logit `z_{p,c}(w) = a + b p + d c`, right-move probability `r_{p,c}(w) = (1 + exp(-z_{p,c}))⁻¹`.
- Diversity coin distribution `μ_c = ε / L + (1 - ε) 1_{c = L}` for `c ∈ {1, ..., L}`.
- Horizon `H = 2 L`, clipped transitions `s⁻ = s - 1` (Nat truncated subtraction = `max(s - 1, 0)`)
  and `s⁺ = min (s + 1) L`.
- Bellman value `V L w h s c` = probability of hitting `c` within `h` steps from `s`.
- Direct inductive failure lower bounds (core of Equations (9) and (10)) and exact path-sum
  representation `V_eq_sum_pathProb` yielding spatial monotonicity of `V_h(s, c)`.
-/

namespace MAIS.O87

open Finset BigOperators MAIS.A8

noncomputable section

/-- Parameter vector `w = (a, b, d) ∈ ℝ³`. -/
abbrev W := Fin 3 → ℝ

/-- Horizon `H = 2 L`. -/
def horizon (L : ℕ) : ℕ := 2 * L

/-- Linear policy logit `z_{p,c}(w) = a + b * p + d * c`. -/
def logit (w : W) (p c : ℕ) : ℝ :=
  w 0 + w 1 * (p : ℝ) + w 2 * (c : ℝ)

/-- Probe logit at test state `s* = (⌈L/2⌉, 0)`: `a + ⌈L/2⌉ b`. -/
def probeLogit (L : ℕ) (w : W) : ℝ :=
  logit w (pStar L) 0

lemma probeLogit_eq (L : ℕ) (w : W) :
    probeLogit L w = w 0 + w 1 * (pStar L : ℝ) := by
  simp [probeLogit, logit]

/-- Logistic sigmoid `σ(z) = (1 + e^{-z})⁻¹`. -/
def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- Right-move probability `r_{p,c}(w) = σ(z_{p,c}(w))`. -/
def probRight (w : W) (p c : ℕ) : ℝ :=
  sigmoid (logit w p c)

/-- Coin training distribution `μ_c = ε / L + (1 - ε) 1_{c = L}`. -/
def coinWeight (L : ℕ) (ε : ℝ) (c : ℕ) : ℝ :=
  ε / (L : ℝ) + if c = L then 1 - ε else 0

/-- Clipped left step `p⁻ = max(p - 1, 0)` (Nat subtraction). -/
def stepLeft (p : ℕ) : ℕ := p - 1

/-- Clipped right step `p⁺ = min(p + 1, L)`. -/
def stepRight (L p : ℕ) : ℕ := min (p + 1) L

/-- Bellman value `V_h(s, c)`: probability of hitting coin `c` within `h` steps from `s`. -/
def V (L : ℕ) (w : W) : ℕ → ℕ → ℕ → ℝ
  | 0, s, c => if s = c then 1 else 0
  | h + 1, s, c =>
      if s = c then 1
      else (1 - probRight w s c) * V L w h (stepLeft s) c +
           probRight w s c * V L w h (stepRight L s) c

/-- Conditional success probability `J_c(w) = (1 / (L + 1)) ∑_{s=0}^L V_{2L}(s, c)`. -/
def Jc (L : ℕ) (w : W) (c : ℕ) : ℝ :=
  (1 / ((L : ℝ) + 1)) * ∑ s ∈ Finset.range (L + 1), V L w (horizon L) s c

/-- Total training objective `J(w) = ∑_{c=1}^L μ_c J_c(w)`. -/
def J (L : ℕ) (ε : ℝ) (w : W) : ℝ :=
  ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Jc L w c

/-! ### Basic positivity and boundedness lemmas -/

lemma sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  positivity

lemma sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right
  have h : 0 < Real.exp (-z) := Real.exp_pos (-z)
  linarith

lemma one_sub_sigmoid (z : ℝ) :
    1 - sigmoid z = Real.exp (-z) * sigmoid z := by
  unfold sigmoid
  have hpos : (1 + Real.exp (-z)) ≠ 0 := by positivity
  field_simp
  ring

lemma one_sub_sigmoid_pos (z : ℝ) : 0 < 1 - sigmoid z := by
  linarith [sigmoid_lt_one z]

lemma one_sub_sigmoid_le_exp_neg (z : ℝ) : 1 - sigmoid z ≤ Real.exp (-z) := by
  rw [one_sub_sigmoid]
  have h1 : sigmoid z ≤ 1 := le_of_lt (sigmoid_lt_one z)
  have h2 : 0 ≤ Real.exp (-z) := le_of_lt (Real.exp_pos (-z))
  nlinarith

lemma sigmoid_ge_half_of_nonneg {z : ℝ} (hz : 0 ≤ z) : (1 : ℝ) / 2 ≤ sigmoid z := by
  unfold sigmoid
  have hexp : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
  linarith

lemma sigmoid_mul_one_sub_ge_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) / 4 ≤ sigmoid z * (1 - sigmoid z) := by
  rw [one_sub_sigmoid]
  have hhalf : (1 : ℝ) / 2 ≤ sigmoid z := sigmoid_ge_half_of_nonneg hz
  have hsq : (1 : ℝ) / 4 ≤ sigmoid z * sigmoid z := by nlinarith
  have hexp : 0 ≤ Real.exp (-z) := le_of_lt (Real.exp_pos (-z))
  nlinarith

lemma hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  unfold sigmoid
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-z) * (-1)) z :=
      (Real.hasDerivAt_exp (-z)).comp z hneg
    simpa using hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hinv := h1.inv hne
  convert hinv using 1
  field_simp
  ring

lemma probRight_pos (w : W) (p c : ℕ) : 0 < probRight w p c :=
  sigmoid_pos _

lemma probRight_lt_one (w : W) (p c : ℕ) : probRight w p c < 1 :=
  sigmoid_lt_one _

lemma one_sub_probRight_pos (w : W) (p c : ℕ) : 0 < 1 - probRight w p c :=
  one_sub_sigmoid_pos _

lemma coinWeight_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℕ} : 0 < coinWeight L ε c := by
  unfold coinWeight
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : 0 < ε / (L : ℝ) := div_pos hε0 hLpos
  split_ifs <;> linarith

lemma coinWeight_ge_div {L : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) (c : ℕ) :
    ε / (L : ℝ) ≤ coinWeight L ε c := by
  unfold coinWeight
  split_ifs <;> linarith

lemma sum_coinWeight {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) :
    ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c = 1 := by
  unfold coinWeight
  rw [Finset.sum_add_distrib]
  have hcard : (Finset.Icc 1 L).card = L := by simp
  have h1 : ∑ _c ∈ Finset.Icc 1 L, ε / (L : ℝ) = ε := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    field_simp
  have h2 : ∑ c ∈ Finset.Icc 1 L, (if c = L then 1 - ε else 0) = 1 - ε := by
    rw [Finset.sum_ite_eq']
    have hmem : L ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hL, le_rfl⟩
    simp [hmem]
  linarith

lemma V_self (L : ℕ) (w : W) (h c : ℕ) : V L w h c c = 1 := by
  cases h <;> simp [V]

lemma V_nonneg (L : ℕ) (w : W) (h s c : ℕ) : 0 ≤ V L w h s c := by
  induction h generalizing s with
  | zero =>
    unfold V
    split_ifs <;> norm_num
  | succ h ih =>
    unfold V
    split_ifs
    · norm_num
    · have h1 := le_of_lt (one_sub_probRight_pos w s c)
      have h2 := le_of_lt (probRight_pos w s c)
      have h3 := ih (stepLeft s)
      have h4 := ih (stepRight L s)
      positivity

lemma V_le_one (L : ℕ) (w : W) (h s c : ℕ) : V L w h s c ≤ 1 := by
  induction h generalizing s with
  | zero =>
    unfold V
    split_ifs <;> norm_num
  | succ h ih =>
    unfold V
    split_ifs
    · norm_num
    · have h1 := le_of_lt (one_sub_probRight_pos w s c)
      have h2 := le_of_lt (probRight_pos w s c)
      have h3 := ih (stepLeft s)
      have h4 := ih (stepRight L s)
      nlinarith

lemma V_mono_h (L : ℕ) (w : W) (s c : ℕ) : Monotone (fun h => V L w h s c) := by
  refine monotone_nat_of_le_succ ?_
  intro h
  induction h generalizing s with
  | zero =>
    unfold V
    split_ifs with hsc
    · norm_num
    · have h1 := le_of_lt (one_sub_probRight_pos w s c)
      have h2 := le_of_lt (probRight_pos w s c)
      have h3 := V_nonneg L w 0 (stepLeft s) c
      have h4 := V_nonneg L w 0 (stepRight L s) c
      positivity
  | succ h ih =>
    unfold V
    split_ifs with hsc
    · norm_num
    · have h1 := le_of_lt (one_sub_probRight_pos w s c)
      have h2 := le_of_lt (probRight_pos w s c)
      have h3 := ih (stepLeft s)
      have h4 := ih (stepRight L s)
      nlinarith

lemma Jc_nonneg (L : ℕ) (w : W) (c : ℕ) : 0 ≤ Jc L w c := by
  unfold Jc
  have h1 : 0 ≤ (1 : ℝ) / ((L : ℝ) + 1) := by positivity
  have h2 : 0 ≤ ∑ s ∈ Finset.range (L + 1), V L w (horizon L) s c :=
    Finset.sum_nonneg fun s _ => V_nonneg L w (horizon L) s c
  positivity

lemma Jc_le_one (L : ℕ) (w : W) (c : ℕ) : Jc L w c ≤ 1 := by
  unfold Jc
  have hsum : ∑ s ∈ Finset.range (L + 1), V L w (horizon L) s c ≤ (L : ℝ) + 1 := by
    calc
      ∑ s ∈ Finset.range (L + 1), V L w (horizon L) s c
        ≤ ∑ _s ∈ Finset.range (L + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => V_le_one L w (horizon L) s c
      _ = (L : ℝ) + 1 := by simp
  have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  simpa using hsum

lemma J_le_one {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : W) :
    J L ε w ≤ 1 := by
  unfold J
  calc
    ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * Jc L w c
      ≤ ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c * 1 := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact mul_le_mul_of_nonneg_left (Jc_le_one L w c) (le_of_lt (coinWeight_pos hL hε0 hε1))
    _ = ∑ c ∈ Finset.Icc 1 L, coinWeight L ε c := by simp
    _ = 1 := sum_coinWeight hL ε

/-! ### Direct inductive failure lower bounds (core of Equations (9) & (10)) -/

/-- For any state `s < c`, the probability of failing to hit `c` in `h` steps is at least
`(1 - r_{c-1, c})^h`, independently of all other policy probabilities. -/
theorem one_sub_V_ge_pow_left {L : ℕ} (w : W) {c : ℕ} (hc : 1 ≤ c) (hcL : c ≤ L)
    (h : ℕ) : ∀ s : ℕ, s < c → (1 - probRight w (c - 1) c) ^ h ≤ 1 - V L w h s c := by
  induction h with
  | zero =>
    intro s hs
    have hne : s ≠ c := ne_of_lt hs
    simp [V, hne]
  | succ h ih =>
    intro s hs
    have hne : s ≠ c := ne_of_lt hs
    simp only [V, hne, ↓reduceIte]
    have hr0 : 0 ≤ probRight w s c := le_of_lt (probRight_pos w s c)
    have hr1 : 0 ≤ 1 - probRight w s c := le_of_lt (one_sub_probRight_pos w s c)
    have hq_nonneg : 0 ≤ 1 - probRight w (c - 1) c := le_of_lt (one_sub_probRight_pos w (c - 1) c)
    have hq_le1 : 1 - probRight w (c - 1) c ≤ 1 := by linarith [probRight_pos w (c - 1) c]
    have hleft_lt : stepLeft s < c := by unfold stepLeft; omega
    have hleft_ih := ih (stepLeft s) hleft_lt
    by_cases hsc1 : s = c - 1
    · subst hsc1
      have hsr : stepRight L (c - 1) = c := by unfold stepRight; omega
      rw [hsr, V_self]
      have heq : 1 - ((1 - probRight w (c - 1) c) * V L w h (stepLeft (c - 1)) c +
          probRight w (c - 1) c * 1) =
          (1 - probRight w (c - 1) c) * (1 - V L w h (stepLeft (c - 1)) c) := by ring
      rw [heq, pow_succ']
      exact mul_le_mul_of_nonneg_left hleft_ih hq_nonneg
    · have hright_lt : stepRight L s < c := by unfold stepRight; omega
      have hright_ih := ih (stepRight L s) hright_lt
      have hcomb : (1 - probRight w (c - 1) c) ^ h ≤
          1 - ((1 - probRight w s c) * V L w h (stepLeft s) c +
               probRight w s c * V L w h (stepRight L s) c) := by nlinarith
      have hpow : (1 - probRight w (c - 1) c) ^ (h + 1) ≤ (1 - probRight w (c - 1) c) ^ h := by
        rw [pow_succ']
        have hp : 0 ≤ (1 - probRight w (c - 1) c) ^ h := pow_nonneg hq_nonneg h
        nlinarith
      linarith

/-- For any state `s > c`, the probability of failing to hit `c` in `h` steps is at least
`r_{c+1, c}^h`, independently of all other policy probabilities. -/
theorem one_sub_V_ge_pow_right {L : ℕ} (w : W) {c : ℕ} (hcL : c < L)
    (h : ℕ) : ∀ s : ℕ, c < s → probRight w (c + 1) c ^ h ≤ 1 - V L w h s c := by
  induction h with
  | zero =>
    intro s hs
    have hne : s ≠ c := ne_of_gt hs
    simp [V, hne]
  | succ h ih =>
    intro s hs
    have hne : s ≠ c := ne_of_gt hs
    simp only [V, hne, ↓reduceIte]
    have hr0 : 0 ≤ probRight w s c := le_of_lt (probRight_pos w s c)
    have hr1 : 0 ≤ 1 - probRight w s c := le_of_lt (one_sub_probRight_pos w s c)
    have hp_nonneg : 0 ≤ probRight w (c + 1) c := le_of_lt (probRight_pos w (c + 1) c)
    have hp_le1 : probRight w (c + 1) c ≤ 1 := le_of_lt (probRight_lt_one w (c + 1) c)
    have hright_gt : c < stepRight L s := by unfold stepRight; omega
    have hright_ih := ih (stepRight L s) hright_gt
    by_cases hsc1 : s = c + 1
    · subst hsc1
      have hsl : stepLeft (c + 1) = c := by unfold stepLeft; omega
      rw [hsl, V_self]
      have heq : 1 - ((1 - probRight w (c + 1) c) * 1 +
          probRight w (c + 1) c * V L w h (stepRight L (c + 1)) c) =
          probRight w (c + 1) c * (1 - V L w h (stepRight L (c + 1)) c) := by ring
      rw [heq, pow_succ']
      exact mul_le_mul_of_nonneg_left hright_ih hp_nonneg
    · have hleft_gt : c < stepLeft s := by unfold stepLeft; omega
      have hleft_ih := ih (stepLeft s) hleft_gt
      have hcomb : probRight w (c + 1) c ^ h ≤
          1 - ((1 - probRight w s c) * V L w h (stepLeft s) c +
               probRight w s c * V L w h (stepRight L s) c) := by nlinarith
      have hpow : probRight w (c + 1) c ^ (h + 1) ≤ probRight w (c + 1) c ^ h := by
        rw [pow_succ']
        have hp : 0 ≤ probRight w (c + 1) c ^ h := pow_nonneg hp_nonneg h
        nlinarith
      linarith

/-! ### Path-sum representation and spatial monotonicity of `V_h(s, c)` -/

/-- One action step (`false` = left, `true` = right). -/
def actionStep (L : ℕ) (s : ℕ) (act : Bool) : ℕ :=
  if act then stepRight L s else stepLeft s

/-- One action step probability at state `s` with coin `c`. -/
def actionProb (w : W) (s c : ℕ) (act : Bool) : ℝ :=
  if act then probRight w s c else 1 - probRight w s c

lemma actionProb_pos (w : W) (s c : ℕ) (act : Bool) : 0 < actionProb w s c act := by
  cases act <;> simp [actionProb, probRight_pos, probRight_lt_one]

lemma actionProb_sum_bool (w : W) (s c : ℕ) :
    actionProb w s c false + actionProb w s c true = 1 := by
  simp [actionProb]

/-- Position along a path `ω : Fin h → Bool` after `t` steps (`0 ≤ t ≤ h`). -/
def pathPos (L : ℕ) (s₀ : ℕ) {h : ℕ} (ω : Fin h → Bool) : ℕ → ℕ
  | 0 => s₀
  | t + 1 =>
      if ht : t < h then actionStep L (pathPos L s₀ ω t) (ω ⟨t, ht⟩)
      else pathPos L s₀ ω t

/-- Whether path `ω : Fin h → Bool` hits coin `c` at some time `t ≤ h`. -/
def pathHits (L c s₀ : ℕ) {h : ℕ} (ω : Fin h → Bool) : Prop :=
  ∃ t : ℕ, t ≤ h ∧ pathPos L s₀ ω t = c

instance (L c s₀ h : ℕ) (ω : Fin h → Bool) : Decidable (pathHits L c s₀ ω) :=
  decidable_of_iff (∃ t : Fin (h + 1), pathPos L s₀ ω t.1 = c)
    ⟨fun ⟨t, ht⟩ => ⟨t.1, Nat.le_of_lt_succ t.2, ht⟩,
     fun ⟨t, hle, ht⟩ => ⟨⟨t, Nat.lt_succ_of_le hle⟩, ht⟩⟩

/-- Probability of executing the length-`h` action sequence `ω` from `s₀` (without stopping early).
Since any stopped path's suffix probabilities sum to 1, summing `pathProb` over `pathHits`
equals `V L w h s₀ c` and summing over `¬ pathHits` equals `1 - V L w h s₀ c`. -/
def pathProb (L : ℕ) (w : W) (c s₀ : ℕ) {h : ℕ} (ω : Fin h → Bool) : ℝ :=
  ∏ t : Fin h, actionProb w (pathPos L s₀ ω t.1) c (ω t)

lemma pathProb_pos (L : ℕ) (w : W) (c s₀ : ℕ) {h : ℕ} (ω : Fin h → Bool) :
    0 < pathProb L w c s₀ ω :=
  Finset.prod_pos fun t _ => actionProb_pos w _ c (ω t)

/-- Split `Fin (h + 1) → Bool` into head `b : Bool` and tail `ω : Fin h → Bool`. -/
def consPath {h : ℕ} (b : Bool) (ω : Fin h → Bool) : Fin (h + 1) → Bool :=
  Fin.cons b ω

lemma pathPos_cons (L s₀ : ℕ) {h : ℕ} (b : Bool) (ω : Fin h → Bool) (t : ℕ) :
    pathPos L s₀ (consPath b ω) (t + 1) = pathPos L (actionStep L s₀ b) ω t := by
  induction t with
  | zero =>
    simp [pathPos, consPath]
  | succ t ih =>
    by_cases ht : t < h
    · have ht1 : t + 1 < h + 1 := Nat.succ_lt_succ ht
      rw [pathPos, dite_eq_left ht1, ih]
      rw [pathPos, dite_eq_left ht]
      rfl
    · have ht1 : ¬ t + 1 < h + 1 := by omega
      rw [pathPos, dite_eq_right ht1, ih]
      rw [pathPos, dite_eq_right ht]

lemma pathProb_cons (L : ℕ) (w : W) (c s₀ : ℕ) {h : ℕ} (b : Bool) (ω : Fin h → Bool) :
    pathProb L w c s₀ (consPath b ω) =
      actionProb w s₀ c b * pathProb L w c (actionStep L s₀ b) ω := by
  unfold pathProb
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Fin.val_zero]
    rfl
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [Fin.val_succ, pathPos_cons]
    rfl

lemma pathHits_cons (L c s₀ : ℕ) {h : ℕ} (b : Bool) (ω : Fin h → Bool) :
    pathHits L c s₀ (consPath b ω) ↔ s₀ = c ∨ pathHits L c (actionStep L s₀ b) ω := by
  constructor
  · rintro ⟨t, hle, ht⟩
    cases t with
    | zero => left; simpa [pathPos] using ht
    | succ t =>
      right
      refine ⟨t, by omega, ?_⟩
      rwa [← pathPos_cons L s₀ b ω t]
  · rintro (rfl | ⟨t, hle, ht⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · refine ⟨t + 1, by omega, ?_⟩
      rwa [pathPos_cons]

lemma sum_pathProb_eq_one (L : ℕ) (w : W) (c s₀ : ℕ) (h : ℕ) :
    ∑ ω : Fin h → Bool, pathProb L w c s₀ ω = 1 := by
  induction h generalizing s₀ with
  | zero =>
    rw [Fintype.sum_unique]
    simp [pathProb]
  | succ h ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (h + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    have hsplit : ∀ b : Bool,
        ∑ ω : Fin h → Bool, pathProb L w c s₀ (Fin.cons b ω) = actionProb w s₀ c b := by
      intro b
      calc
        ∑ ω : Fin h → Bool, pathProb L w c s₀ (Fin.cons b ω)
          = ∑ ω : Fin h → Bool, actionProb w s₀ c b * pathProb L w c (actionStep L s₀ b) ω := by
              refine Finset.sum_congr rfl fun ω _ => pathProb_cons L w c s₀ b ω
        _ = actionProb w s₀ c b * ∑ ω : Fin h → Bool, pathProb L w c (actionStep L s₀ b) ω := by
              rw [← Finset.mul_sum]
        _ = actionProb w s₀ c b := by rw [ih, mul_one]
    simp_rw [hsplit]
    rw [Fintype.sum_bool, add_comm]
    exact actionProb_sum_bool w s₀ c

/-- Exact path-sum identity for `V L w h s₀ c`. -/
theorem V_eq_sum_pathProb (L : ℕ) (w : W) (c s₀ : ℕ) (h : ℕ) :
    V L w h s₀ c = ∑ ω : Fin h → Bool, if pathHits L c s₀ ω then pathProb L w c s₀ ω else 0 := by
  induction h generalizing s₀ with
  | zero =>
    rw [Fintype.sum_unique]
    simp [V, pathHits, pathPos, pathProb]
  | succ h ih =>
    by_cases hsc : s₀ = c
    · subst hsc
      rw [V_self]
      have hall : ∀ ω : Fin (h + 1) → Bool, pathHits L s₀ s₀ ω :=
        fun ω => ⟨0, Nat.zero_le _, rfl⟩
      simp_rw [ite_eq_left (hall _)]
      exact (sum_pathProb_eq_one L w s₀ s₀ (h + 1)).symm
    · conv_lhs => simp only [V, hsc, ↓reduceIte]
      rw [← (Fin.consEquiv (fun _ : Fin (h + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ b : Bool,
          ∑ ω : Fin h → Bool,
            (if pathHits L c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
             then pathProb L w c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
             else 0) =
          actionProb w s₀ c b * V L w h (actionStep L s₀ b) c := by
        intro b
        have hiff : ∀ ω : Fin h → Bool,
            pathHits L c s₀ (consPath b ω) ↔ pathHits L c (actionStep L s₀ b) ω := by
          intro ω
          simpa [hsc] using pathHits_cons L c s₀ b ω
        calc
          ∑ ω : Fin h → Bool,
              (if pathHits L c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
               then pathProb L w c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
               else 0)
            = ∑ ω : Fin h → Bool,
                actionProb w s₀ c b *
                  (if pathHits L c (actionStep L s₀ b) ω
                   then pathProb L w c (actionStep L s₀ b) ω else 0) := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                have hprob : pathProb L w c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω)) =
                    actionProb w s₀ c b * pathProb L w c (actionStep L s₀ b) ω :=
                  pathProb_cons L w c s₀ b ω
                by_cases h1 : pathHits L c (actionStep L s₀ b) ω
                · have h2 : pathHits L c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω)) :=
                    (hiff ω).mpr h1
                  rw [ite_eq_left h2, ite_eq_left h1, hprob]
                · have h2 : ¬ pathHits L c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω)) :=
                    mt (hiff ω).mp h1
                  rw [ite_eq_right h2, ite_eq_right h1, mul_zero]
          _ = actionProb w s₀ c b * V L w h (actionStep L s₀ b) c := by
                rw [← Finset.mul_sum, ih]
      symm
      calc
        ∑ b : Bool, ∑ ω : Fin h → Bool,
            (if pathHits L c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
             then pathProb L w c s₀ ((Fin.consEquiv (fun _ : Fin (h + 1) => Bool)) (b, ω))
             else 0)
          = ∑ b : Bool, actionProb w s₀ c b * V L w h (actionStep L s₀ b) c :=
              Finset.sum_congr rfl fun b _ => hterm b
        _ = _ := by
              rw [Fintype.sum_bool, add_comm]
              simp [actionProb, actionStep]

/-- Exact path-sum identity for failure probability `1 - V L w h s₀ c`. -/
theorem one_sub_V_eq_sum_failed (L : ℕ) (w : W) (c s₀ : ℕ) (h : ℕ) :
    1 - V L w h s₀ c =
      ∑ ω : Fin h → Bool, if ¬ pathHits L c s₀ ω then pathProb L w c s₀ ω else 0 := by
  have hsum : (∑ ω : Fin h → Bool, if pathHits L c s₀ ω then pathProb L w c s₀ ω else 0) +
      (∑ ω : Fin h → Bool, if ¬ pathHits L c s₀ ω then pathProb L w c s₀ ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ω : Fin h → Bool,
          ((if pathHits L c s₀ ω then pathProb L w c s₀ ω else 0) +
           (if ¬ pathHits L c s₀ ω then pathProb L w c s₀ ω else 0))
        = ∑ ω : Fin h → Bool, pathProb L w c s₀ ω := by
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ = 1 := sum_pathProb_eq_one L w c s₀ h
  rw [V_eq_sum_pathProb]
  linarith

/-! ### Spatial monotonicity of `V_h(s, c)` via strong Markov / first-hitting decomposition -/

/-- Stronger spatial comparison: for `s₁ ≤ s₂ ≤ c`, `V_h(s₁, c) ≤ V_h(s₂, c)`.
Proved cleanly by induction on `h` using the auxiliary statement:
`∀ s ≤ c, V_h(s, c) ≤ V_h(s + 1, c)`? Wait: we prove directly by induction on `h`
using the fact that a path from `s₁ < s₂ ≤ c` hitting `c` in `h` steps must hit `s₂`
at some first time `k ≤ h`! Even simpler: define `hitTarget L a c w h s` = prob of
hitting `a` in `≤ h` steps without hitting `c`, or prove directly via induction on `h`
with the general Markov coupling on `V_h(s, c)`!
Wait: we can prove `∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ c → V L w h s₁ c ≤ V L w h s₂ c` by induction on `h`
IF we prove the hitting-time decomposition `V L w h s₁ c ≤ V L w h s₂ c`:
At `s₁ < s₂ ≤ c`:
- `s₁ = c` impossible.
- If `s₂ = c`: `V_h(s₁, c) ≤ 1 = V_h(c, c)`.
- Actually, let's prove the exact Bellman strong Markov inequality for ANY `a ≤ c`:
  for every `h`, `V L w h s c ≤ V L w h a c` whenever `s ≤ a ≤ c`!
  Proof by induction on `h`!
  Wait: why did direct induction on `h` fail earlier? Only when `s₂ = s₁ + 1`!
  Let's use `V_h(s, c) = ∑_{t=0}^h P(first hit of a is at time t) * V_{h-t}(a, c) ≤ (∑ P) * V_h(a, c) ≤ V_h(a, c)`!
  Let `F_hit(h, s, a)` be the probability of hitting `a` within `h` steps from `s` (`= V L w h s a`!).
  Wait: we don't even need `first hit`! Look at this 5-line Bellman induction:
  Claim: For all `s ≤ a ≤ c` and all `h : ℕ`,
  `V L w h s c ≤ V L w h a c`?!
  Wait: for `s < a ≤ c`, define `U(h, s) := if s < a then V L w h s c else V L w h a c`?
  Check `U(h, s) ≤ V L w h a c`!
  - `h = 0`: `s < a ≤ c ⇒ s ≠ c ⇒ V_0(s, c) = 0 ≤ V_0(a, c)`.
  - `h → h + 1`: For `s < a`:
    `s⁻ < a`, so by IH `V_h(s⁻, c) ≤ V_h(a, c) ≤ V_{h+1}(a, c)`.
    AND `s⁺ ≤ a`!
    - If `s⁺ < a`: by IH `V_h(s⁺, c) ≤ V_h(a, c) ≤ V_{h+1}(a, c)`!
    - If `s⁺ = a`: `V_h(s⁺, c) = V_h(a, c) ≤ V_{h+1}(a, c)`!!
    OH!! BOTH `V_h(s⁻, c)` AND `V_h(s⁺, c)` ARE `≤ V_h(a, c) ≤ V_{h+1}(a, c)`!!
    SO THEIR CONVEX COMBINATION `V_{h+1}(s, c)` IS `≤ V_{h+1}(a, c)`!!
-/
theorem V_mono_left {L : ℕ} (w : W) {c : ℕ} (h : ℕ) :
    ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ c → V L w h s₁ c ≤ V L w h s₂ c := by
  induction h with
  | zero =>
    intro s₁ s₂ h12 h2c
    unfold V
    split_ifs with h1 h2
    · rfl
    · omega
    · norm_num
    · rfl
  | succ h ih =>
    intro s₁ s₂ h12 h2c
    by_cases heq : s₁ = s₂
    · subst heq; rfl
    · have hlt : s₁ < s₂ := lt_of_le_of_ne h12 heq
      have hne1 : s₁ ≠ c := by omega
      conv_lhs => simp only [V, hne1, ↓reduceIte]
      have hr0 : 0 ≤ probRight w s₁ c := le_of_lt (probRight_pos w s₁ c)
      have hr1 : 0 ≤ 1 - probRight w s₁ c := le_of_lt (one_sub_probRight_pos w s₁ c)
      have hleft : V L w h (stepLeft s₁) c ≤ V L w h s₂ c :=
        ih (by unfold stepLeft; omega) h2c
      have hright : V L w h (stepRight L s₁) c ≤ V L w h s₂ c :=
        ih (by unfold stepRight; omega) h2c
      have hmono : V L w h s₂ c ≤ V L w (h + 1) s₂ c :=
        V_mono_h L w s₂ c (Nat.le_succ h)
      nlinarith

/-- Symmetric spatial monotonicity above the coin: for `c ≤ s₁ ≤ s₂`, `V_h(s₂, c) ≤ V_h(s₁, c)`. -/
theorem V_antitone_right {L : ℕ} (w : W) {c : ℕ} (h : ℕ) :
    ∀ {s₁ s₂ : ℕ}, c ≤ s₁ → s₁ ≤ s₂ → s₁ ≤ L → V L w h s₂ c ≤ V L w h s₁ c := by
  induction h with
  | zero =>
    intro s₁ s₂ hc1 h12 _
    unfold V
    split_ifs with h2 h1
    · rfl
    · omega
    · norm_num
    · rfl
  | succ h ih =>
    intro s₁ s₂ hc1 h12 h1L
    by_cases heq : s₁ = s₂
    · subst heq; rfl
    · have hlt : s₁ < s₂ := lt_of_le_of_ne h12 heq
      have hne2 : s₂ ≠ c := by omega
      conv_lhs => simp only [V, hne2, ↓reduceIte]
      have hr0 : 0 ≤ probRight w s₂ c := le_of_lt (probRight_pos w s₂ c)
      have hr1 : 0 ≤ 1 - probRight w s₂ c := le_of_lt (one_sub_probRight_pos w s₂ c)
      have hleft : V L w h (stepLeft s₂) c ≤ V L w h s₁ c :=
        ih hc1 (by unfold stepLeft; omega) h1L
      have hright : V L w h (stepRight L s₂) c ≤ V L w h s₁ c :=
        ih hc1 (by unfold stepRight; omega) h1L
      have hmono : V L w h s₁ c ≤ V L w (h + 1) s₁ c :=
        V_mono_h L w s₁ c (Nat.le_succ h)
      nlinarith

end

end MAIS.O87
