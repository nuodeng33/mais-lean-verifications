import O34BoundaryCompanion
namespace O34
noncomputable section
open Set

def rowGap (g : Bool → Bool → ℝ) (x : Bool) := g x true-g x false
def colGap (g : Bool → Bool → ℝ) (y : Bool) := g true y-g false y

theorem boundary_forward_fiber_exact (g : Bool → Bool → ℝ) {l a a' : ℝ}
    (b b' : Bool → ℝ) (f : Bool) (hbase' : ForwardFeasible l a' b')
    (hv : rowGap g (!f) ≠ 0) (he : ∃ y, colGap g y ≠ 0)
    (hK : Companion l (b (!f)) = {b f})
    (H : ∀ i j, forward g a b i j = forward g a' b' i j) :
    a'=a ∧ b'=b := by
  have hbv : b' (!f) = b (!f) := by
    have hh := H (hard (!f)) .idle
    cases f <;> simp [hard,forward,rootWeight,response,rowGap] at hh hv ⊢ <;>
      exact (hh.resolve_right hv).symm
  have hbf : b' f = b f := by
    have hm : b' f ∈ Companion l (b (!f)) := by
      rw [← hbv]
      rcases hbase' with ⟨_,h0,h1,hd⟩
      cases f
      · exact ⟨h0,by simpa [abs_sub_comm] using hd⟩
      · exact ⟨h1,hd⟩
    rwa [hK,mem_singleton_iff] at hm
  obtain ⟨y,hy⟩ := he
  have hh := H .idle (hard y)
  have hR : (a'-a)*colGap g y=0 := by
    cases y <;> simp only [colGap,forward,rootWeight,response,hard] at hh ⊢ <;> nlinarith only [hh]
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp hR).resolve_right hy),?_⟩
  funext x
  cases f <;> cases x <;> assumption

theorem reverse_fiber_visible_col (g : Bool → Bool → ℝ)
    (a r : ℝ) (b u : Bool → ℝ)
    (H : ∀ i j, forward g a b i j = reverse g r u i j)
    (y : Bool) (hy : colGap g y ≠ 0) : u y = a := by
  have hh := H .idle (hard y)
  have hE : (u y-a)*colGap g y=0 := by
    cases y <;> simp only [colGap,forward,reverse,rootWeight,response,hard] at hh ⊢ <;>
      nlinarith only [hh]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right hy)

theorem boundary_no_opposite_fiber (g : Bool → Bool → ℝ)
    {l a r : ℝ} (b u : Bool → ℝ) (hl : 0 < l) (hrev : ForwardFeasible l r u)
    (hy : ∃ y, colGap g y ≠ 0)
    (hno : (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l a = ∅) :
    ¬ ∀ i j, forward g a b i j = reverse g r u i j := by
  intro H
  rcases hno with ⟨hf,ht⟩ | hK
  · have h0 := reverse_fiber_visible_col g a r b u H false hf
    have h1 := reverse_fiber_visible_col g a r b u H true ht
    have hh := hrev.2.2.2
    rw [h0,h1,sub_self,abs_zero] at hh
    exact (not_lt_of_ge hh) hl
  · obtain ⟨y,hy⟩ := hy
    have hEq := reverse_fiber_visible_col g a r b u H y hy
    have Hm : u (!y) ∈ Companion l a := by
      rw [← hEq]
      rcases hrev with ⟨_,h0,h1,hd⟩
      cases y
      · exact ⟨h1,hd⟩
      · exact ⟨h0,by simpa [abs_sub_comm] using hd⟩
    rwa [hK,mem_empty_iff_false] at Hm

def childDirection (h : Fin 3 → ℝ) (i : Bool) : ℝ := if i then h 2 else h 1

theorem boundary_tangent_flat_bound {l a : ℝ} {b : Bool → ℝ} {h : Fin 3 → ℝ}
    (f : Bool) (hl : 0 < l) (h3 : l ≤ 1/3)
    (hbase : ForwardFeasible l a b) (hh : forwardTangent l a b h)
    (hK : Companion l (b (!f)) = {b f}) :
    |childDirection h f| ≤ |childDirection h (!f)| := by
  have hbvis : Box l (b (!f)) := by cases f; exact hbase.2.2.1; exact hbase.2.1
  obtain ⟨_,hEnd | hEnd⟩ := (companion_singleton_boundary_iff hl h3 hbvis).1 hK
  · have h0 : 0 ≤ childDirection h f := by
      cases f
      · exact hh.2.1.1 hEnd.1
      · exact hh.2.2.1.1 hEnd.1
    have hchain : childDirection h f ≤ childDirection h (!f) := by
      rcases hEnd with ⟨hf,hv⟩
      cases f
      · apply sub_nonneg.mp (hh.2.2.2.1 _)
        change b true-b false=l
        change b false=l at hf
        change b true=2*l at hv
        linarith
      · apply sub_nonneg.mp (hh.2.2.2.2 _)
        change b false-b true=l
        change b true=l at hf
        change b false=2*l at hv
        linarith
    rw [abs_of_nonneg h0,abs_of_nonneg (h0.trans hchain)]
    exact hchain
  · have h0 : childDirection h f ≤ 0 := by
      cases f
      · exact hh.2.1.2 hEnd.1
      · exact hh.2.2.1.2 hEnd.1
    have hchain : childDirection h (!f) ≤ childDirection h f := by
      rcases hEnd with ⟨hf,hv⟩
      cases f
      · apply sub_nonneg.mp (hh.2.2.2.2 _)
        change b false-b true=l
        change b false=1-l at hf
        change b true=1-2*l at hv
        linarith
      · apply sub_nonneg.mp (hh.2.2.2.1 _)
        change b true-b false=l
        change b true=1-l at hf
        change b false=1-2*l at hv
        linarith
    rw [abs_of_nonpos h0,abs_of_nonpos (hchain.trans h0)]
    linarith

#print axioms boundary_forward_fiber_exact
#print axioms boundary_no_opposite_fiber
#print axioms boundary_tangent_flat_bound
end
end O34
