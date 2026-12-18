import O34ExactCrossingDual
namespace O34
noncomputable section

def J (l x : ℝ) : Prop := 3*l/2 ≤ x ∧ x ≤ 1-3*l/2

def midTable (l m : ℝ) (x : Bool) : ℝ := if x then m+l/2 else m-l/2

def midPair (l a b m n : ℝ) : PairParams := ⟨a,b,midTable l m,midTable l n⟩

theorem midpoint_positive_iff (l a b m n : ℝ) (hl : 0 ≤ l) :
    Pos l (midPair l a b m n) ↔ Box l a ∧ Box l b ∧ J l m ∧ J l n := by
  have hgap (z : ℝ) : midTable l z true-midTable l z false = l := by
    simp [midTable]
  have hbox (z : ℝ) : (∀ x, Box l (midTable l z x)) ↔ J l z := by
    constructor
    · intro h
      have h0 := h false
      have h1 := h true
      simp [Box,midTable] at h0 h1
      exact ⟨by linarith [h0.1],by linarith [h1.2]⟩
    · intro h x
      rcases h with ⟨h0,h1⟩
      cases x <;> simp [Box,midTable] <;> constructor <;> linarith
  unfold Pos Sat
  change ((Box l a ∧ Box l b ∧ (∀ x, Box l (midTable l m x)) ∧
      (∀ x, Box l (midTable l n x)) ∧ |midTable l m true-midTable l m false| = l ∧
        |midTable l n true-midTable l n false| = l) ∧
      midTable l m true-midTable l m false = l ∧ midTable l n true-midTable l n false = l) ↔ _
  simp only [hgap,abs_of_nonneg hl,hbox,and_true]

theorem positive_pair_midpoint_chart {l : ℝ} {q : PairParams} (h : Pos l q) :
    ∃ a b m n, q = midPair l a b m n := by
  refine ⟨q.a,q.b,(q.u false+q.u true)/2,(q.v false+q.v true)/2,?_⟩
  rcases q with ⟨a,b,u,v⟩
  have hu := h.2.1
  have hv := h.2.2
  change u true-u false = l at hu
  change v true-v false = l at hv
  have hU : u = midTable l ((u false+u true)/2) := by
    funext x
    cases x <;> simp [midTable] <;> linarith
  have hV : v = midTable l ((v false+v true)/2) := by
    funext x
    cases x <;> simp [midTable] <;> linarith
  unfold midPair
  congr

theorem positive_feasible {l : ℝ} {q : PairParams} (h : Pos l q) : Feasible l q := by
  rcases h.1 with ⟨ha,hb,hu,hv,hs,ht⟩
  exact ⟨ha,hb,hu,hv,hs.ge,ht.ge⟩

def Program (g : Bool → Bool → ℝ) (l a b m n p r t : ℝ) : Prop :=
  Box l a ∧ Box l b ∧ J l m ∧ J l n ∧
    p ∈ Set.Icc (0:ℝ) 1 ∧ r ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) (1/2) ∧
      CrossEpigraph g (midPair l a b m n) p r t

/-- Actual seven-variable epigraph, at every original threshold δ in
[0,1/2], against the full feasible opposite-graph coordinate chart. -/
theorem threshold_le_iff_seven_variable
    (g : Bool → Bool → ℝ) {l δ : ℝ} (hl : 0 < l)
    (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (hδ : δ ∈ Set.Icc (0:ℝ) (1/2)) :
    (∃ q, Feasible l q ∧ regretD g q ≤ δ) ↔
    ∃ a b m n p r t, Program g l a b m n p r t ∧ t ≤ δ := by
  constructor
  · rintro ⟨q,hq,hval⟩
    obtain ⟨z,hz,hzD⟩ := exact_feasible_to_positive_nonincrease g hl hg q hq
    obtain ⟨a,b,m,n,rfl⟩ := positive_pair_midpoint_chart hz
    obtain ⟨ha,hb,hm,hn⟩ := (midpoint_positive_iff l a b m n hl.le).1 hz
    obtain ⟨p,hp,r,hr,H⟩ := (regret_epigraph_iff g _ δ hδ.1 hplus hminus).1
      (hzD.trans hval)
    exact ⟨a,b,m,n,p,r,δ,⟨ha,hb,hm,hn,hp,hr,hδ,H⟩,le_rfl⟩
  · rintro ⟨a,b,m,n,p,r,t,⟨ha,hb,hm,hn,hp,hr,ht,H⟩,htδ⟩
    have hz := (midpoint_positive_iff l a b m n hl.le).2 ⟨ha,hb,hm,hn⟩
    exact ⟨midPair l a b m n,positive_feasible hz,
      (regretD_le_of_cross_epigraph g _ p r t ht.1 H).trans htδ⟩

#print axioms midpoint_positive_iff
#print axioms positive_pair_midpoint_chart
#print axioms threshold_le_iff_seven_variable
end
end O34
