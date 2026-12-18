import O34ThresholdAlgebraic

namespace O34.RelativeAlgebraicity
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.RealQuantifierElimination
open scoped Polynomial
open private parameters from O34ThresholdQE
open private splitPolynomial from MAISRealQuantifierElimination

noncomputable section

def evalOver {ι : Type*} (K : Subfield ℝ) (x : ι → K) : Expr ι → K
  | .polynomial p => MvPolynomial.aeval x p
  | .add a b => evalOver K x a + evalOver K x b
  | .neg a => -evalOver K x a
  | .mul a b => evalOver K x a * evalOver K x b
  | .inv a => (evalOver K x a)⁻¹

theorem coe_evalOver {ι : Type*} (K : Subfield ℝ) (x : ι → K) (e : Expr ι) :
    ((evalOver K x e : K) : ℝ) = e.eval (fun i => (x i : ℝ)) := by
  induction e with
  | polynomial p =>
    change K.subtype (MvPolynomial.aeval x p) = MvPolynomial.aeval (fun i => (x i : ℝ)) p
    rw [MvPolynomial.map_aeval]
    have h : K.subtype.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := Subsingleton.elim _ _
    rw [h]
    rfl
  | add a b ha hb => simp [evalOver, Expr.eval, ha, hb]
  | neg a ha => simp [evalOver, Expr.eval, ha]
  | mul a b ha hb => simp [evalOver, Expr.eval, ha, hb]
  | inv a ha => simp [evalOver, Expr.eval, ha]

def polynomialOver {ι : Type*} (K : Subfield ℝ) (x : ι → K) : Coefficients ι → K[X]
  | [] => 0
  | a :: r => Polynomial.C (evalOver K x a) + Polynomial.X * polynomialOver K x r

theorem map_polynomialOver {ι : Type*} (K : Subfield ℝ) (x : ι → K) (c : Coefficients ι) :
    (polynomialOver K x c).map K.subtype = specialize (fun i => (x i : ℝ)) c := by
  induction c with
  | nil => simp [polynomialOver]
  | cons a r ih => simp [polynomialOver, ih, coe_evalOver]

theorem testRoot_isAlgebraicOver {ι : Type*} (K : Subfield ℝ) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ K) (t : SignTree (Option ι) Bool) (s : ℝ)
    (hs : s ∈ testRoots t x) : IsAlgebraic K s := by
  classical
  obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hs
  let q := polynomialOver K (fun i => ⟨x i, hx i⟩) (splitPolynomial p)
  have hmap : q.map K.subtype = specialize x (splitPolynomial p) := map_polynomialOver K _ _
  have hn := Polynomial.ne_zero_of_mem_roots (Multiset.mem_toFinset.mp hp)
  have hzero : (q.map K.subtype).eval s = 0 := by
    rw [hmap]
    exact (Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hp)
  refine ⟨q,fun h => hn (by simpa [h] using hmap.symm),?_⟩
  change Polynomial.eval₂ K.subtype s q = 0
  rw [←Polynomial.eval_map]
  exact hzero

/-- Printed Theorem 10.7's relative algebraicity, without assuming the
input gaps or margin are themselves algebraic over the rationals. -/
theorem original_threshold_algebraic_over_input_field
    (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ s q, Feasible l q ∧ regretD g q = s ∧ (∀ p, Feasible l p → s ≤ regretD g p) ∧
      IsAlgebraic (Subfield.closure (Set.range (parameters g l))) s := by
  obtain ⟨s,hs,q,hq,eq,hmin⟩ := exact_threshold_finite_extraction g hl h3 hg hplus hminus
  have H : s ∈ finiteValues thresholdTree (parameters g l) := by rw [hs]; simp
  have H' : s ∈ testRoots thresholdTree (parameters g l) := (Finset.mem_filter.mp H).1
  exact ⟨s,q,hq,eq,hmin,testRoot_isAlgebraicOver (Subfield.closure (Set.range (parameters g l))) (parameters g l)
    (fun i => Subfield.subset_closure (Set.mem_range_self i)) thresholdTree s H'⟩

#print axioms original_threshold_algebraic_over_input_field
end
end O34.RelativeAlgebraicity
