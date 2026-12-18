import O34GaugeContrast
namespace O34
noncomputable section

theorem regular_forward_fiber_exact (g : Bool → Bool → ℝ) (a a' : ℝ) (b b' : Bool → ℝ)
    (d0 : g false true-g false false ≠ 0) (d1 : g true true-g true false ≠ 0)
    (he : ∃ y, g true y-g false y ≠ 0)
    (H : ∀ i j, forward g a b i j = forward g a' b' i j) :
    a'=a ∧ b'=b := by
  have hb0 : b' false = b false := by
    have hh := H .hard0 .idle
    simp [forward,rootWeight,response] at hh
    exact (hh.resolve_right d0).symm
  have hb1 : b' true = b true := by
    have hh := H .hard1 .idle
    simp [forward,rootWeight,response] at hh
    exact (hh.resolve_right d1).symm
  obtain ⟨y,hy⟩ := he
  have hh := H .idle (hard y)
  have hR : (a'-a)*(g true y-g false y)=0 := by
    cases y <;> simp only [forward,rootWeight,response,hard] at hh ⊢ <;> nlinarith only [hh]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hR).resolve_right hy),funext fun x => by cases x <;> assumption⟩

theorem regular_forward_no_opposite_fiber (g : Bool → Bool → ℝ)
    {l a r : ℝ} (b u : Bool → ℝ)
    (hl : 0 < l) (hbase : ForwardFeasible l a b)
    (d0 : g false true-g false false ≠ 0) (d1 : g true true-g true false ≠ 0) :
    ¬ ∀ i j, forward g a b i j = reverse g r u i j := by
  intro H
  have hb0 : b false = r := by
    have hh := H .hard0 .idle
    simp [forward,reverse,rootWeight,response] at hh
    have hp : (b false-r)*(g false true-g false false)=0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right d0)
  have hb1 : b true = r := by
    have hh := H .hard1 .idle
    simp [forward,reverse,rootWeight,response] at hh
    have hp : (b true-r)*(g true true-g true false)=0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right d1)
  have hh := hbase.2.2.2
  rw [hb0,hb1,sub_self,abs_zero] at hh
  exact (not_lt_of_ge hh) hl

#print axioms regular_forward_fiber_exact
#print axioms regular_forward_no_opposite_fiber
end
end O34
