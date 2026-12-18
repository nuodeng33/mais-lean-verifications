import O34ParameterComplements
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
namespace O34
noncomputable section

structure PairParams where
  a : ℝ
  b : ℝ
  u : Bool → ℝ
  v : Bool → ℝ

def PairParams.compX (p : PairParams) : PairParams :=
  ⟨1-p.a,p.b,p.u,fun y => 1-p.v y⟩
def PairParams.compY (p : PairParams) : PairParams :=
  ⟨p.a,1-p.b,fun x => 1-p.u x,p.v⟩

def profilePairs (g : Bool → Bool → ℝ) (p : PairParams) : Set (ℝ × ℝ) :=
  Set.range (fun i : Profile × Profile => (forward g p.a p.u i.1 i.2, reverse g p.b p.v i.1 i.2))

def overlap (z : ℝ × ℝ) : ℝ :=
  if z.1*z.2 ≥ 0 then 0 else |z.1*z.2|/(|z.1|+|z.2|)

def regretD (g : Bool → Bool → ℝ) (p : PairParams) : ℝ :=
  sSup (overlap '' convexHull ℝ (profilePairs g p))

theorem regretD_compX (g : Bool → Bool → ℝ) (p : PairParams) :
    regretD g p.compX = regretD g p := by
  unfold regretD
  rw [show profilePairs g p.compX = profilePairs g p from pair_range_eq_x g p.a p.b p.u p.v]

theorem regretD_compY (g : Bool → Bool → ℝ) (p : PairParams) :
    regretD g p.compY = regretD g p := by
  unfold regretD
  rw [show profilePairs g p.compY = profilePairs g p from pair_range_eq_y g p.a p.b p.u p.v]

def Box (l x : ℝ) : Prop := l ≤ x ∧ x ≤ 1-l

private theorem box_compl {l x : ℝ} (hx : Box l x) : Box l (1-x) := by
  unfold Box at *
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

def Sat (l : ℝ) (p : PairParams) : Prop :=
  Box l p.a ∧ Box l p.b ∧ (∀ x, Box l (p.u x)) ∧ (∀ y, Box l (p.v y)) ∧
    |p.u true-p.u false| = l ∧ |p.v true-p.v false| = l

def Pos (l : ℝ) (p : PairParams) : Prop :=
  Sat l p ∧ p.u true-p.u false = l ∧ p.v true-p.v false = l

private theorem satX {l : ℝ} {p : PairParams} (h : Sat l p) : Sat l p.compX := by
  rcases h with ⟨ha,hb,hu,hv,du,dv⟩
  refine ⟨box_compl ha,hb,hu,fun y => box_compl (hv y),du,?_⟩
  change |(1-p.v true)-(1-p.v false)| = l
  rw [show (1-p.v true)-(1-p.v false) = -(p.v true-p.v false) by ring, abs_neg,dv]

private theorem satY {l : ℝ} {p : PairParams} (h : Sat l p) : Sat l p.compY := by
  rcases h with ⟨ha,hb,hu,hv,du,dv⟩
  refine ⟨ha,box_compl hb,fun x => box_compl (hu x),hv,?_,dv⟩
  change |(1-p.u true)-(1-p.u false)| = l
  rw [show (1-p.u true)-(1-p.u false) = -(p.u true-p.u false) by ring, abs_neg,du]

theorem saturated_to_positive_cell (g : Bool → Bool → ℝ) {l : ℝ} {p : PairParams}
    (h : Sat l p) : ∃ q, Pos l q ∧ regretD g q = regretD g p := by
  let q := if 0 ≤ p.u true-p.u false then p else p.compY
  have hq : Sat l q := by
    unfold q
    split
    · exact h
    · exact satY h
  have hu : q.u true-q.u false = l := by
    have he := h.2.2.2.2.1
    unfold q
    split
    · rename_i hpos
      simpa only [abs_of_nonneg hpos] using he
    · rename_i hneg
      change (1-p.u true)-(1-p.u false) = l
      rw [show (1-p.u true)-(1-p.u false) = -(p.u true-p.u false) by ring]
      simpa only [abs_of_neg (lt_of_not_ge hneg)] using he
  have hD : regretD g q = regretD g p := by
    unfold q
    split
    · rfl
    · exact regretD_compY g p
  by_cases hp : 0 ≤ q.v true-q.v false
  · exact ⟨q,⟨hq,hu,by simpa only [abs_of_nonneg hp] using hq.2.2.2.2.2⟩,hD⟩
  · refine ⟨q.compX,⟨satX hq,hu,?_⟩,(regretD_compX g q).trans hD⟩
    change (1-q.v true)-(1-q.v false) = l
    rw [show (1-q.v true)-(1-q.v false) = -(q.v true-q.v false) by ring]
    simpa only [abs_of_neg (lt_of_not_ge hp)] using hq.2.2.2.2.2

theorem exact_regret_image_saturated_eq_positive (g : Bool → Bool → ℝ) (l : ℝ) :
    regretD g '' {p | Sat l p} = regretD g '' {p | Pos l p} := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hval⟩ := saturated_to_positive_cell g hp
    exact ⟨q,hq,hval⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp.1,rfl⟩

#print axioms regretD_compX
#print axioms regretD_compY
#print axioms exact_regret_image_saturated_eq_positive
end
end O34
