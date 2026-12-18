import O34ThresholdExactOutput

namespace O34.AlgebraicThreshold
noncomputable section

/-- The paper's algebraic inputs guarantee algebraic threshold and a certified
isolator. For the search itself, the explicit input names serve as its data. -/
theorem original_algebraic_inputs (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (hgA : ∀ x y, IsAlgebraic ℚ (g x y)) (hlA : IsAlgebraic ℚ l) :
    ∃ s q, O34.Feasible l q ∧ O34.regretD g q = s ∧
      (∀ p, O34.Feasible l p → s ≤ O34.regretD g p) ∧ IsAlgebraic ℚ s ∧
      ∃ d : RootName, d.names s := by
  have hi : ∀ i : Param, IsAlgebraic ℚ (pack g l i) := fun i => by
    rcases i with ij | j
    · exact hgA ij.1 ij.2
    · exact hlA
  have hx (i : Param) : ∃ d : RootName, d.names (pack g l i) := (name_exists_iff _).2 (hi i)
  choose c hc using hx
  obtain ⟨s,q,k,hq,hEq,hmin,hA,_,_,hN⟩ :=
    original_exact_graph_threshold_output g hl h3 hg hplus hminus c hc
  exact ⟨s,q,hq,hEq,hmin,hA,enumerateNames k,hN⟩

#print axioms original_algebraic_inputs
end
end O34.AlgebraicThreshold
