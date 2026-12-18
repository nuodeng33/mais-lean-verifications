import O34ThresholdQE
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List

/-!
Algebraic isolation for O34's literal optimum graph.
The quantifier eliminator is the pinned MAIS O3 module. This file builds
the application and makes explicit the nonzero-output and termination gates.
-/

namespace O34.AlgebraicThreshold
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial SignType Set Filter
open scoped Topology
noncomputable section

/-- A nonzero rational polynomial and two rational endpoints. -/
structure RootName where
  poly : Polynomial ℚ
  lo : ℚ
  hi : ℚ

def RootName.hit (c : RootName) (s : ℝ) : Prop :=
  Polynomial.aeval s c.poly = 0 ∧ (c.lo : ℝ) < s ∧ s < (c.hi : ℝ)

def RootName.names (c : RootName) (s : ℝ) : Prop :=
  c.poly ≠ 0 ∧ ∀ u, c.hit u ↔ u = s

theorem name_exists_iff (s : ℝ) : (∃ c : RootName, c.names s) ↔ IsAlgebraic ℚ s := by
  constructor
  · rintro ⟨c,hn,hi⟩
    exact ⟨c.poly,hn,((hi s).2 rfl).1⟩
  · rintro ⟨p,hp,hroot⟩
    let others := p.rootSet ℝ \ {s}
    have hf : others.Finite := (p.rootSet_finite ℝ).diff
    have hs : s ∈ othersᶜ := by simp [others]
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hf.isClosed.isOpen_compl.mem_nhds hs)
    obtain ⟨l,hal,hls⟩ := exists_rat_btwn ha
    obtain ⟨u,hsu,hub⟩ := exists_rat_btwn hb
    refine ⟨⟨p,l,u⟩,hp,fun r => ⟨?_,?_⟩⟩
    · rintro ⟨he,hl,hu⟩
      by_contra hne
      exact hab ⟨hal.trans hl,hu.trans hub⟩
        ⟨Polynomial.mem_rootSet.mpr ⟨hp,he⟩,hne⟩
    · rintro rfl
      exact ⟨hroot,hls,hsu⟩

def rootCheck {I : Type} (c : RootName) (p : MvPolynomial I ℚ) : Formula I :=
  .and (.atom (Polynomial.aeval p c.poly) 0)
    (.and (.atom (p-C c.lo) 1) (.atom (C c.hi-p) 1))

@[simp] theorem root_check_correct {I : Type} (c : RootName)
    (p : MvPolynomial I ℚ) (x : I → ℝ) :
    (rootCheck c p).Holds x ↔ c.hit (aeval x p) := by
  simp [rootCheck,Formula.Holds,RootName.hit,← Polynomial.aeval_algHom_apply,
    sign_eq_one_iff, sub_pos]

abbrev Param := (Bool × Bool) ⊕ Unit
def pack (g : Bool → Bool → ℝ) (l : ℝ) : Param → ℝ :=
  Sum.elim (fun ij => g ij.1 ij.2) (fun _ => l)
private def equivParam : Fin 5 ≃ Param := Fintype.equivOfCardEq (by decide)

private def embedFree : O34.Free → Fin 5 ⊕ Unit :=
  Sum.elim (fun ij => .inl (equivParam.symm (.inl ij)))
    (Sum.elim (fun _ => .inl (equivParam.symm (.inr ()))) (fun _ => .inr ()))

/-- Bind the original five algebraic inputs by their literal isolating names,
retaining one free output variable over the rationals. -/
def outputFormula (c : Param → RootName) : Formula Unit :=
  Formula.existsFin (.and
    (.allFinite fun i : Fin 5 => rootCheck (c (equivParam i)) (X (.inl i)))
    (O34.optimumFormula.rename embedFree))

theorem output_formula_correct (g : Bool → Bool → ℝ) (l s : ℝ)
    (c : Param → RootName) (hc : ∀ i, (c i).names (pack g l i)) :
    (outputFormula c).Holds (fun _ => s) ↔
      (∃ z ∈ O34.programSet g l, O34.level z = s) ∧
        ∀ z ∈ O34.programSet g l, s ≤ O34.level z := by
  simp only [outputFormula, Formula.holds_existsFin, Formula.Holds, Formula.holds_allFinite,
    root_check_correct, aeval_X, Sum.elim_inl, Formula.holds_rename]
  have hcomp : (Sum.elim (pack g l ∘ equivParam) (fun _ : Unit => s)) ∘ embedFree =
      Sum.elim (fun ij => g ij.1 ij.2) (Sum.elim (fun _ => l) (fun _ => s)) := by
    funext i
    rcases i with i | (i | i)
    · simp [embedFree,pack]
    · simp [embedFree,pack]
    · rfl
  rw [← O34.optimum_formula_correct]
  constructor
  · rintro ⟨v,hv,h⟩
    have he : v = pack g l ∘ equivParam := funext fun i => ((hc (equivParam i)).2 _).1 (hv i)
    simpa only [he,hcomp] using h
  · intro h
    exact ⟨pack g l ∘ equivParam,fun i => ((hc (equivParam i)).2 _).2 rfl,by rwa [hcomp]⟩

private def toUnivariate (p : MvPolynomial Unit ℚ) : Polynomial ℚ :=
  aeval (fun _ => Polynomial.X) p

private theorem eval_toUnivariate (r : ℝ) (p : MvPolynomial Unit ℚ) :
    Polynomial.aeval r (toUnivariate p) = aeval (fun _ => r) p := by
  let f := (Polynomial.aeval (R := ℚ) r).comp
    (aeval (R := ℚ) (fun _ : Unit => (Polynomial.X : Polynomial ℚ)))
  have h : (f ∘ X) = (fun _ : Unit => r) := by funext i; simp [f]
  change f p = _
  rw [aeval_unique f,h]

/-- At a nonroot, or for the identically zero polynomial, the sign is locally fixed. -/
private theorem sign_stability (p : MvPolynomial Unit ℚ) (s : ℝ)
    (h : toUnivariate p ≠ 0 → Polynomial.aeval s (toUnivariate p) ≠ 0) :
    ∀ᶠ u in 𝓝 s, sign (aeval (fun _ => u) p) = sign (aeval (fun _ => s) p) := by
  simp only [← eval_toUnivariate]
  by_cases hp : toUnivariate p = 0
  · exact Eventually.of_forall fun _ => by simp [hp]
  rcases lt_or_gt_of_ne (h hp) with hneg | hpos
  · have he := (toUnivariate p).continuous_aeval.continuousAt.eventually (gt_mem_nhds hneg)
    filter_upwards [he] with u hu
    exact (sign_neg hu).trans (sign_neg hneg).symm
  · have he := (toUnivariate p).continuous_aeval.continuousAt.eventually (lt_mem_nhds hpos)
    filter_upwards [he] with u hu
    exact (sign_pos hu).trans (sign_pos hpos).symm

/-- Any singleton accepted sign-tree output is a root of a nonzero rational
polynomial. Zero test polynomials cannot supply this witness. -/
theorem singleton_tree_algebraic (t : SignTree Unit Bool) (s : ℝ)
    (ht : ∀ u, t.run (fun _ => u) = true ↔ u = s) : IsAlgebraic ℚ s := by
  by_contra hn
  have stable (x : SignTree Unit Bool) :
      ∀ᶠ u in 𝓝 s, x.run (fun _ => u) = x.run (fun _ => s) := by
    induction x with
    | leaf => exact Eventually.of_forall fun _ => rfl
    | test p f ih =>
      have hs := sign_stability p s (fun hp he => hn ⟨toUnivariate p,hp,he⟩)
      filter_upwards [hs,ih (sign (aeval (fun _ => s) p))] with u hu he
      simpa only [SignTree.run_test,hu] using he
  have H : {s} ∈ 𝓝 s := by
    filter_upwards [stable t] with u hu
    exact (ht u).1 (hu.trans ((ht s).2 rfl))
  exact infinite_of_mem_nhds s H (finite_singleton s)

#print axioms name_exists_iff
#print axioms output_formula_correct
#print axioms singleton_tree_algebraic
end
end O34.AlgebraicThreshold
