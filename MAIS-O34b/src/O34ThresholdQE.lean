import O34ProgramAttainment
import MAISRealQuantifierElimination
namespace O34
open MAIS.RealQuantifierElimination
open MvPolynomial SignType
noncomputable section

private def pw {R : Type*} [Ring R] (a : R) : Profile → R
  | .hard0 => 0 | .hard1 => 1 | .idle => a | .flip => 1-a

private def pr {R : Type*} [Ring R] (g0 g1 b : R) : Profile → R
  | .hard0 => g0 | .hard1 => g1
  | .idle => g0+b*(g1-g0) | .flip => g1-b*(g1-g0)

private def leftGap {R : Type*} [Ring R] (g : Bool → Bool → R)
    (a m h : R) (i j : Profile) : R :=
  (1-pw a i)*pr (g false false) (g false true) (m-h) j +
    pw a i*pr (g true false) (g true true) (m+h) j

private def rightGap {R : Type*} [Ring R] (g : Bool → Bool → R)
    (b n h : R) (i j : Profile) : R :=
  (1-pw b j)*pr (g false false) (g true false) (n-h) i +
    pw b j*pr (g false true) (g true true) (n+h) i

private def crossing {R : Type*} [Ring R] (p x y : R) : R := (1-p)^2*x-p^2*y
private def nn {ι : Type} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p (-1))
private def zero {ι : Type} (p : MvPolynomial ι ℚ) : Formula ι := .atom p 0

@[simp] private theorem holds_nn {ι : Type} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (nn p).Holds x ↔ 0 ≤ aeval x p := by
  change (sign (aeval x p) ≠ -1) ↔ _
  simp only [ne_eq, sign_eq_neg_one_iff, not_lt]

@[simp] private theorem holds_zero {ι : Type} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (zero p).Holds x ↔ aeval x p = 0 := sign_eq_zero_iff

abbrev Free := (Bool × Bool) ⊕ (Unit ⊕ Unit)
abbrev Coords := Fin 7 ⊕ Free
private def inputs (g : Bool → Bool → ℝ) (l s : ℝ) : Free → ℝ :=
  Sum.elim (fun xy => g xy.1 xy.2) (Sum.elim (fun _ => l) (fun _ => s))
private def cv (i : Fin 7) : MvPolynomial Coords ℚ := X (.inl i)
private def gv (x y : Bool) : MvPolynomial Coords ℚ := X (.inr (.inl (x,y)))
private def lv : MvPolynomial Coords ℚ := X (.inr (.inr (.inl ())))
private def sv : MvPolynomial Coords ℚ := X (.inr (.inr (.inr ())))

section
local notation "A" => cv 0
local notation "B" => cv 1
local notation "M" => cv 2
local notation "N" => cv 3
local notation "P" => cv 4
local notation "Rr" => cv 5
local notation "Tt" => cv 6
local notation "Hh" => (C (1/2 : ℚ) * lv)
local notation "Jj" => (C (3/2 : ℚ) * lv)
local infixr:35 " ⋏ₒ " => Formula.and

private def boxAtoms : Formula Coords :=
  nn (A-lv) ⋏ₒ nn (1-lv-A) ⋏ₒ nn (B-lv) ⋏ₒ nn (1-lv-B) ⋏ₒ
  nn (M-Jj) ⋏ₒ nn (1-Jj-M) ⋏ₒ nn (N-Jj) ⋏ₒ nn (1-Jj-N) ⋏ₒ
  nn P ⋏ₒ nn (1-P) ⋏ₒ nn Rr ⋏ₒ nn (1-Rr) ⋏ₒ nn Tt ⋏ₒ nn (C (1/2 : ℚ)-Tt)

private def tag : Fin 4 → Profile := ![.hard0,.hard1,.idle,.flip]

private def crossAtoms : Formula Coords :=
  Formula.allFinite fun i : Fin 4 => Formula.allFinite fun j : Fin 4 =>
    let x := leftGap gv A M Hh (tag i) (tag j)
    let y := rightGap gv B N Hh (tag i) (tag j)
    nn (Tt-crossing P x y) ⋏ₒ nn (Tt-crossing Rr y x)

private theorem tag_onto : Function.Surjective tag := by
  intro i
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem cross_correct (g : Bool → Bool → ℝ) (l s : ℝ) (v : Fin 7 → ℝ) :
    crossAtoms.Holds (Sum.elim v (inputs g l s)) ↔
      CrossEpigraph g (midPair l (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5) (v 6) := by
  have hhalf : (1/2:ℝ)*l = l/2 := by ring
  have hhalf' : (2:ℝ)⁻¹*l = l/2 := by ring
  have h (i j : Profile) :
      ((nn (Tt-crossing P (leftGap gv A M Hh i j) (rightGap gv B N Hh i j)) ⋏ₒ
        nn (Tt-crossing Rr (rightGap gv B N Hh i j) (leftGap gv A M Hh i j))).Holds
          (Sum.elim v (inputs g l s))) ↔
      crossLinear (v 4) (point g (midPair l (v 0) (v 1) (v 2) (v 3)) i j) ≤ v 6 ∧
      crossLinear (v 5) (point g (midPair l (v 0) (v 1) (v 2) (v 3)) i j).swap ≤ v 6 := by
    cases i <;> cases j <;>
      norm_num [Formula.Holds, cv,gv,lv,inputs,leftGap,rightGap,pw,pr,crossing,
        crossLinear_apply,point,midPair,midTable,forward,reverse,rootWeight,response,
        sub_nonneg,hhalf,hhalf']
  simp only [crossAtoms, Formula.holds_allFinite, h, CrossEpigraph]
  exact ⟨fun H i j => by
    obtain ⟨a,rfl⟩ := tag_onto i
    obtain ⟨b,rfl⟩ := tag_onto j
    exact H a b, fun H i j => H (tag i) (tag j)⟩

private def feasibleAtoms : Formula Coords := boxAtoms ⋏ₒ crossAtoms

private theorem feasible_correct (g : Bool → Bool → ℝ) (l s : ℝ) (v : Fin 7 → ℝ) :
    feasibleAtoms.Holds (Sum.elim v (inputs g l s)) ↔
      Program g l (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have hj : (3/2:ℝ)*l = 3*l/2 := by ring
  have hj' : (3:ℝ)*2⁻¹*l = 3*l/2 := by ring
  change boxAtoms.Holds _ ∧ crossAtoms.Holds _ ↔ _
  rw [cross_correct]
  unfold boxAtoms Program Box J
  simp only [Formula.Holds, holds_nn, map_sub, map_mul, map_one, aeval_X, aeval_C,
    cv,lv,Sum.elim_inl,Sum.elim_inr,inputs,Set.mem_Icc, sub_nonneg, and_assoc]
  norm_num [hj,hj']

/-- The two original one-sided threshold tests, with seven quantified coordinates. -/
def atMostFormula : Formula Free :=
  Formula.existsFin (feasibleAtoms ⋏ₒ nn (sv-Tt))

def atLeastFormula : Formula Free :=
  .not (Formula.existsFin (feasibleAtoms ⋏ₒ (Formula.atom (Tt-sv) (-1))))

/-- Exact optimum graph, not just threshold feasibility: attainable at s and no feasible t<s. -/
def optimumFormula : Formula Free :=
  (Formula.existsFin (feasibleAtoms ⋏ₒ zero (Tt-sv))) ⋏ₒ
  atLeastFormula

private def tuple (v : Fin 7 → ℝ) : Seven := (v 0,v 1,v 2,v 3,v 4,v 5,v 6)

theorem at_most_formula_correct (g : Bool → Bool → ℝ) (l s : ℝ) :
    atMostFormula.Holds (inputs g l s) ↔ ∃ z ∈ programSet g l, level z ≤ s := by
  rw [atMostFormula, Formula.holds_existsFin]
  change (∃ v, feasibleAtoms.Holds (Sum.elim v (inputs g l s)) ∧
    (nn (sv-Tt)).Holds (Sum.elim v (inputs g l s))) ↔ _
  simp_rw [feasible_correct]
  simp only [holds_nn, map_sub, aeval_X, cv,sv,
    Sum.elim_inl,Sum.elim_inr,inputs,sub_nonneg]
  constructor
  · rintro ⟨v,hv,ht⟩
    exact ⟨tuple v,hv,ht⟩
  · rintro ⟨z,hz,ht⟩
    exact ⟨![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,level z],hz,ht⟩

theorem at_least_formula_correct (g : Bool → Bool → ℝ) (l s : ℝ) :
    atLeastFormula.Holds (inputs g l s) ↔ ∀ z ∈ programSet g l, s ≤ level z := by
  change ¬(Formula.existsFin _).Holds _ ↔ _
  rw [Formula.holds_existsFin]
  change (¬∃ v, feasibleAtoms.Holds (Sum.elim v (inputs g l s)) ∧
    (Formula.atom (Tt-sv) (-1)).Holds (Sum.elim v (inputs g l s))) ↔ _
  simp_rw [feasible_correct]
  simp only [Formula.Holds, map_sub, aeval_X, cv,sv,
    Sum.elim_inl,Sum.elim_inr,inputs,sign_eq_neg_one_iff,sub_neg,not_exists,not_and,not_lt]
  constructor
  · intro H z hz
    exact H (![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,level z]) hz
  · intro H v hv
    exact H (tuple v) hv

theorem optimum_formula_correct (g : Bool → Bool → ℝ) (l s : ℝ) :
    optimumFormula.Holds (inputs g l s) ↔
      (∃ z ∈ programSet g l, level z = s) ∧ ∀ z ∈ programSet g l, s ≤ level z := by
  change (Formula.existsFin _).Holds _ ∧ ¬(Formula.existsFin _).Holds _ ↔ _
  simp only [Formula.holds_existsFin]
  change (∃ v, feasibleAtoms.Holds (Sum.elim v (inputs g l s)) ∧
    (zero (Tt-sv)).Holds (Sum.elim v (inputs g l s))) ∧
    ¬(∃ v, feasibleAtoms.Holds (Sum.elim v (inputs g l s)) ∧
      (Formula.atom (Tt-sv) (-1)).Holds (Sum.elim v (inputs g l s))) ↔ _
  simp_rw [feasible_correct]
  simp only [holds_zero, Formula.Holds, map_sub, aeval_X, cv,sv,
    Sum.elim_inl,Sum.elim_inr,inputs,sub_eq_zero,sign_eq_neg_one_iff,sub_neg,not_exists,not_and,
    not_lt]
  let vec (z : Seven) : Fin 7 → ℝ := ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,level z]
  constructor
  · rintro ⟨⟨v,hv,hs⟩,hm⟩
    exact ⟨⟨tuple v,hv,hs⟩,fun z hz => hm (vec z) hz⟩
  · rintro ⟨⟨z,hz,hs⟩,hm⟩
    exact ⟨⟨vec z,hz,hs⟩,fun v hv => hm (tuple v) hv⟩

theorem eliminated_optimum_correct (g : Bool → Bool → ℝ) (l s : ℝ) :
    optimumFormula.eliminate.run (inputs g l s) = true ↔
      (∃ z ∈ programSet g l, level z = s) ∧ ∀ z ∈ programSet g l, s ≤ level z :=
  (Formula.eliminate_correct _ _).trans (optimum_formula_correct _ _ _)

abbrev Parameters := (Bool × Bool) ⊕ Unit

private def separateLevel : Free → Option Parameters :=
  Sum.elim (some ∘ Sum.inl) (Sum.elim (some ∘ Sum.inr) (fun _ => none))

private def parameters (g : Bool → Bool → ℝ) (l : ℝ) : Parameters → ℝ :=
  Sum.elim (fun xy => g xy.1 xy.2) (fun _ => l)

def thresholdTree := (optimumFormula.rename separateLevel).eliminate

theorem thresholdTree_correct (g : Bool → Bool → ℝ) (l s : ℝ) :
    thresholdTree.run (fun i => Option.elim i s (parameters g l)) = true ↔
      (∃ z ∈ programSet g l, level z = s) ∧ ∀ z ∈ programSet g l, s ≤ level z := by
  rw [thresholdTree, Formula.eliminate_correct, Formula.holds_rename]
  have h : (fun i => Option.elim i s (parameters g l)) ∘ separateLevel = inputs g l s := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [h]
  exact optimum_formula_correct _ _ _

/-- A finite exact extraction rule: precisely the unique true threshold survives the
specialized-root list. This specification does not run a real-algebraic isolator. -/
theorem exact_threshold_finite_extraction (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Set.Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ t, finiteValues thresholdTree (parameters g l) = {t} ∧
      ∃ q, Feasible l q ∧ regretD g q = t ∧ ∀ p, Feasible l p → t ≤ regretD g p := by
  obtain ⟨z,hz,hmin⟩ := exact_program_attains g hl.le h3 hg
  obtain ⟨w,hw,q,hq,hEq,hqmin⟩ := exact_program_attained_graph_threshold g hl h3 hg hplus hminus
  have opt (s : ℝ) :
      thresholdTree.run (fun i => Option.elim i s (parameters g l)) = true ↔ s = level z := by
    rw [thresholdTree_correct]
    constructor
    · rintro ⟨⟨y,hy,hyEq⟩,hymin⟩
      exact le_antisymm (hymin z hz) (hyEq ▸ hmin y hy)
    · rintro rfl
      exact ⟨⟨z,hz,rfl⟩,hmin⟩
  have hfin : {s : ℝ | thresholdTree.run (fun i => Option.elim i s (parameters g l)) = true}.Finite := by
    convert Set.finite_singleton (level z) using 1
    ext s
    exact opt s
  have heq : level w = level z := le_antisymm
    (by
      have hbase : Program g l z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 (level z) := hz
      obtain ⟨r,hr,hrD⟩ := (threshold_le_iff_seven_variable g hl hg hplus hminus hbase.2.2.2.2.2.2.1).2
        ⟨_,_,_,_,_,_,_,hbase,le_rfl⟩
      exact (hqmin r hr).trans hrD)
    (hmin w hw)
  refine ⟨level z,?_,q,hq,hEq.trans heq,fun r hr => heq ▸ hqmin r hr⟩
  ext s
  rw [mem_finiteValues_iff _ _ hfin, opt, Finset.mem_singleton]

#print axioms exact_threshold_finite_extraction
#print axioms at_most_formula_correct
#print axioms at_least_formula_correct
#print axioms optimum_formula_correct
#print axioms eliminated_optimum_correct
end
end
end O34
