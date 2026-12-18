import O34ThresholdAlgebraic

namespace O34.AlgebraicThreshold
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial SignType
noncomputable section

private def rationalValue (p : MvPolynomial Empty ℚ) : ℚ := aeval Empty.elim p

private theorem rational_value_correct (x : Empty → ℝ) (p : MvPolynomial Empty ℚ) :
    (rationalValue p : ℝ) = aeval x p := by
  let f := (Algebra.ofId ℚ ℝ).comp (aeval (R := ℚ) (Empty.elim : Empty → ℚ))
  have hf : f ∘ X = x := by funext i; exact i.elim
  change f p = _
  rw [aeval_unique f,hf]

/-- A closed sign tree is evaluated entirely using rational arithmetic. -/
def rationalRun : SignTree Empty Bool → Bool
  | .leaf b => b
  | .test p next => rationalRun (next (sign (rationalValue p)))

private theorem rational_run_correct (t : SignTree Empty Bool) (x : Empty → ℝ) :
    rationalRun t = t.run x := by
  induction t with
  | leaf => rfl
  | test p next ih =>
    have hs : sign (rationalValue p) = sign (aeval x p) := by
      rw [← rational_value_correct x p]
      simp [sign_apply]
    rw [rationalRun,hs,ih,SignTree.run_test]

private def impl {I : Type} (p q : Formula I) : Formula I := .not (.and p (.not q))

@[simp] private theorem impl_correct {I : Type} (p q : Formula I) (x : I → ℝ) :
    (impl p q).Holds x ↔ (p.Holds x → q.Holds x) := by simp [impl,Formula.Holds]

private def universalAgreement (t : SignTree Unit Bool) (c : RootName) : Formula Empty :=
  let p := rootCheck c (X () : MvPolynomial Unit ℚ)
  let q := Formula.ofSignTree t
  Formula.forall_ ((Formula.and (impl p q) (impl q p)).rename (fun _ => none))

def checkName (t : SignTree Unit Bool) (c : RootName) : Bool :=
  decide (c.poly ≠ 0) && rationalRun (universalAgreement t c).eliminate

theorem check_name_correct (t : SignTree Unit Bool) (s : ℝ)
    (ht : ∀ u, t.run (fun _ => u) = true ↔ u = s) (c : RootName) :
    checkName t c = true ↔ c.names s := by
  classical
  rw [checkName, Bool.and_eq_true, decide_eq_true_eq, rational_run_correct _ (Empty.elim : Empty → ℝ),
    Formula.eliminate_correct]
  apply and_congr_right
  intro _
  simp only [universalAgreement, Formula.forall_, Formula.Holds, not_exists,
    Formula.holds_rename, impl_correct, root_check_correct, aeval_X,
    Formula.holds_ofSignTree, not_not]
  change (∀ u : ℝ, (c.hit u → t.run (fun _ => u) = true) ∧
      (t.run (fun _ => u) = true → c.hit u)) ↔ _
  simp only [ht, iff_def]

private def listPoly (a : List ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range a.length, Polynomial.monomial i (a[i]?.getD 0)

/-- Rational name enumeration; repetitions and invalid names are allowed. -/
def enumerateNames (k : ℕ) : RootName :=
  let e := (Encodable.decode k : Option (List ℚ × ℚ × ℚ)).getD ([],0,0)
  ⟨listPoly e.1,e.2.1,e.2.2⟩

theorem enumerate_names_surjective : Function.Surjective enumerateNames := by
  rintro ⟨p,l,u⟩
  let a := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i)
  refine ⟨Encodable.encode (a,l,u),?_⟩
  simp only [enumerateNames,Encodable.encodek,Option.getD_some,RootName.mk.injEq,and_self,and_true]
  unfold listPoly a
  rw [List.length_ofFn]
  refine Eq.trans ?_ (Polynomial.as_sum_range p).symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [List.getElem?_ofFn,dif_pos (Finset.mem_range.mp hi)]
  rfl

/-- The finite prefix certificate justifies termination of the exhaustive
rational-test specification. It is not runtime extraction of Lean's QE. -/
theorem first_isolator (t : SignTree Unit Bool) (s : ℝ)
    (ht : ∀ u, t.run (fun _ => u) = true ↔ u = s) :
    ∃ k : ℕ, checkName t (enumerateNames k) = true ∧
      (∀ j < k, checkName t (enumerateNames j) = false) ∧
      (enumerateNames k).names s := by
  classical
  obtain ⟨c,hc⟩ := (name_exists_iff s).2 (singleton_tree_algebraic t s ht)
  obtain ⟨k,rfl⟩ := enumerate_names_surjective c
  have hex : ∃ j, checkName t (enumerateNames j) = true := ⟨k,(check_name_correct t s ht _).2 hc⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_,(check_name_correct t s ht _).1 (Nat.find_spec hex)⟩
  intro j hj
  exact Bool.eq_false_iff.mpr (Nat.find_min hex hj)

theorem original_exact_graph_threshold_output (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (c : Param → RootName) (hc : ∀ i, (c i).names (pack g l i)) :
    ∃ s q k, O34.Feasible l q ∧ O34.regretD g q = s ∧
      (∀ p, O34.Feasible l p → s ≤ O34.regretD g p) ∧ IsAlgebraic ℚ s ∧
      checkName (outputFormula c).eliminate (enumerateNames k) = true ∧
      (∀ j < k, checkName (outputFormula c).eliminate (enumerateNames j) = false) ∧
      (enumerateNames k).names s := by
  obtain ⟨z,hz,q,hq,hEq,hmin⟩ := O34.exact_program_attained_graph_threshold g hl h3 hg hplus hminus
  have H (w : ℝ) :
      (outputFormula c).eliminate.run (fun _ => w) = true ↔ w = O34.level z := by
    rw [Formula.eliminate_correct, output_formula_correct g l w c hc]
    obtain ⟨v,hv,hvmin⟩ := O34.exact_program_attains g hl.le h3 hg
    have hZ : O34.level z ≤ O34.level v := by
      have hb : O34.Program g l v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
        v.2.2.2.2.2.1 (O34.level v) := hv
      obtain ⟨p,hp,hp'⟩ := (O34.threshold_le_iff_seven_variable g hl hg hplus hminus
        hb.2.2.2.2.2.2.1).2 ⟨_,_,_,_,_,_,_,hb,le_rfl⟩
      exact (hmin p hp).trans hp'
    constructor
    · rintro ⟨⟨u,hu,hu'⟩,hum⟩
      exact le_antisymm (hum z hz) (hZ.trans (hu' ▸ hvmin u hu))
    · rintro rfl
      exact ⟨⟨z,hz,rfl⟩,fun u hu => hZ.trans (hvmin u hu)⟩
  obtain ⟨k,hk,hfirst,hname⟩ := first_isolator _ _ H
  exact ⟨_,q,k,hq,hEq,hmin,singleton_tree_algebraic _ _ H,hk,hfirst,hname⟩

#print axioms check_name_correct
#print axioms enumerate_names_surjective
#print axioms first_isolator
#print axioms original_exact_graph_threshold_output
end
end O34.AlgebraicThreshold
