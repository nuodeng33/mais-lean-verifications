import O34ZeroSliceFinite
namespace O34
noncomputable section
open Set

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def profDerivative : Profile → ℝ
  | .hard0 => 0 | .hard1 => 0 | .idle => 1 | .flip => -1

def forwardJac (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (h : Fin 3 → ℝ)
    (ij : Profile × Profile) : ℝ :=
  profDerivative ij.1 *
      (response (g true false) (g true true) (b true) ij.2 -
        response (g false false) (g false true) (b false) ij.2) * h 0 +
    (1-rootWeight a ij.1) * profDerivative ij.2 * (g false true-g false false) * h 1 +
    rootWeight a ij.1 * profDerivative ij.2 * (g true true-g true false) * h 2

def tangentBox (l x u : ℝ) : Prop :=
  (x = l → 0 ≤ u) ∧ (x = 1-l → u ≤ 0)

def forwardTangent (l a : ℝ) (b : Bool → ℝ) (h : Fin 3 → ℝ) : Prop :=
  tangentBox l a (h 0) ∧ tangentBox l (b false) (h 1) ∧ tangentBox l (b true) (h 2) ∧
    (b true-b false = l → 0 ≤ h 2-h 1) ∧
    (b false-b true = l → 0 ≤ h 1-h 2)

def baseV (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (ij : Profile×Profile) : ℝ :=
  forward g a b ij.1 ij.2

def sixLPFeasible (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ) (h : Fin 3 → ℝ) : Prop :=
  forwardTangent l a b h ∧
  (∀ i, baseV g a b i = 0 → |forwardJac g a b h i| ≤ 1) ∧
  (∀ i j, 0 < baseV g a b i → baseV g a b j < 0 →
    |tieValue (baseV g a b) (forwardJac g a b h) i j| ≤ 1)

def signedCoordinateObjective (k : Fin 3) (s : Bool) (h : Fin 3 → ℝ) : ℝ :=
  if s then h k else -(h k)

theorem six_lp_feasible_exact (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (hplus : ∃ i, 0 < baseV g a b i) (hminus : ∃ i, baseV g a b i < 0)
    (h : Fin 3 → ℝ) :
    sixLPFeasible g l a b h ↔
      forwardTangent l a b h ∧ zeroSupport (baseV g a b) (forwardJac g a b h) ≤ 1 := by
  unfold sixLPFeasible
  rw [zeroSupport_le_iff_exact_tie_tests _ _ _ hplus hminus]

/-- The six signed coordinate objectives have exactly the same common
upper bounds as the original sup-norm objective over its tangent slice. -/
theorem six_lp_common_upper_exact (g : Bool → Bool → ℝ) (l a K : ℝ) (b : Bool → ℝ)
    (hK : 0 ≤ K) (hplus : ∃ i, 0 < baseV g a b i) (hminus : ∃ i, baseV g a b i < 0) :
    (∀ h, forwardTangent l a b h →
      zeroSupport (baseV g a b) (forwardJac g a b h) ≤ 1 → ‖h‖ ≤ K) ↔
    ∀ (k : Fin 3) (s : Bool) h, sixLPFeasible g l a b h → signedCoordinateObjective k s h ≤ K := by
  constructor
  · intro H k s h hf
    obtain ⟨ht,hz⟩ := (six_lp_feasible_exact g l a b hplus hminus h).1 hf
    have hn : |h k| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ k).trans (H h ht hz)
    cases s
    · exact (neg_le_abs _).trans hn
    · exact (le_abs_self _).trans hn
  · intro H h ht hz
    have hf := (six_lp_feasible_exact g l a b hplus hminus h).2 ⟨ht,hz⟩
    apply (pi_norm_le_iff_of_nonneg hK).2
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by have hh := H i false h hf; change -(h i) ≤ K at hh; linarith,
      H i true h hf⟩

#print axioms six_lp_feasible_exact
#print axioms six_lp_common_upper_exact
end
end O34
