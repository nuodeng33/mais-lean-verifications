import O34ProgramAttainment
import Mathlib.Algebra.MvPolynomial.CommRing

namespace O34
open MvPolynomial
noncomputable section

abbrev SevenPoly := MvPolynomial (Fin 7) ℝ

private theorem deg_sub {p q : SevenPoly} {k : ℕ}
    (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    (p-q).totalDegree ≤ k := (totalDegree_sub _ _).trans (max_le hp hq)

private theorem deg_add {p q : SevenPoly} {k : ℕ}
    (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    (p+q).totalDegree ≤ k := (totalDegree_add _ _).trans (max_le hp hq)

private theorem deg_mul {p q : SevenPoly} {k l : ℕ}
    (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ l) :
    (p*q).totalDegree ≤ k+l := (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem deg_sq {p : SevenPoly} {k : ℕ} (hp : p.totalDegree ≤ k) :
    (p^2).totalDegree ≤ k+k := by simpa only [pow_two] using deg_mul hp hp

private def wp (a : SevenPoly) : Profile → SevenPoly
  | .hard0 => 0 | .hard1 => 1 | .idle => a | .flip => 1-a

private def rp (g0 g1 : ℝ) (b : SevenPoly) : Profile → SevenPoly
  | .hard0 => C g0 | .hard1 => C g1
  | .idle => C g0+b*C (g1-g0) | .flip => C g1-b*C (g1-g0)

private def child (l : ℝ) (x : Bool) (m : Fin 7) : SevenPoly :=
  if x then X m + C (l/2) else X m - C (l/2)

private def gapP (g : Bool → Bool → ℝ) (l : ℝ) (a m : Fin 7) (i j : Profile) : SevenPoly :=
  (1-wp (X a) i)*rp (g false false) (g false true) (child l false m) j +
    wp (X a) i*rp (g true false) (g true true) (child l true m) j

private theorem wp_degree (k : Fin 7) (i : Profile) : (wp (X k) i).totalDegree ≤ 1 := by
  cases i
  · simp [wp]
  · simp [wp]
  · simp [wp,totalDegree_X]
  · exact deg_sub (by simp) (by simp [totalDegree_X])

private theorem child_degree (l : ℝ) (x : Bool) (m : Fin 7) : (child l x m).totalDegree ≤ 1 := by
  cases x
  · exact deg_sub (by simp [totalDegree_X]) (by simp)
  · exact deg_add (by simp [totalDegree_X]) (by simp)

private theorem rp_degree (g0 g1 : ℝ) (b : SevenPoly) (i : Profile) (hb : b.totalDegree ≤ 1) :
    (rp g0 g1 b i).totalDegree ≤ 1 := by
  have h : (b * C (g1-g0)).totalDegree ≤ 1 := by
    simpa using (deg_mul hb (by rw [totalDegree_C] : (C (g1-g0) : SevenPoly).totalDegree ≤ 0))
  cases i
  · simp [rp]
  · simp [rp]
  · exact deg_add (by simp) h
  · exact deg_sub (by simp) h

private theorem gap_degree (g : Bool → Bool → ℝ) (l : ℝ) (a m : Fin 7) (i j : Profile) :
    (gapP g l a m i j).totalDegree ≤ 2 :=
  deg_add (deg_mul (deg_sub (by simp) (wp_degree a i)) (rp_degree _ _ _ j (child_degree l false m)))
    (deg_mul (wp_degree a i) (rp_degree _ _ _ j (child_degree l true m)))

private def xp (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) := gapP g l 0 2 i j
private def yp (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) := gapP (fun x y => g y x) l 1 3 j i

private def slackP (p : Fin 7) (x y : SevenPoly) : SevenPoly :=
  X 6 - ((1-X p)^2*x-(X p)^2*y)

def leftPolynomial (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) : SevenPoly :=
  slackP 4 (xp g l i j) (yp g l i j)

def rightPolynomial (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) : SevenPoly :=
  slackP 5 (yp g l i j) (xp g l i j)

private theorem slack_degree (p : Fin 7) (x y : SevenPoly) (hx : x.totalDegree ≤ 2)
    (hy : y.totalDegree ≤ 2) : (slackP p x y).totalDegree ≤ 4 :=
  by
    have ha : ((X p : SevenPoly)).totalDegree ≤ 1 := by rw [totalDegree_X]
    have hb : ((1-X p : SevenPoly)).totalDegree ≤ 1 := deg_sub (by simp) ha
    have hz : ((X (6 : Fin 7) : SevenPoly)).totalDegree ≤ 4 := by rw [totalDegree_X]; decide
    exact deg_sub hz (deg_sub (deg_mul (deg_sq hb) hx) (deg_mul (deg_sq ha) hy))

private def evalSeven (z : Seven) : Fin 7 → ℝ :=
  ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,level z]

/-- The original 32 constraints are tests of degree ≤4 in the seven
optimization coordinates at fixed g and lambda. This is not a degree
claim about the optimum scalar as algebraic function of its input. -/
theorem exact_profile_polynomial_degree (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) :
    (leftPolynomial g l i j).totalDegree ≤ 4 ∧ (rightPolynomial g l i j).totalDegree ≤ 4 ∧
    ∀ z, aeval (evalSeven z) (leftPolynomial g l i j) = level z-leftForm g l i j z ∧
        aeval (evalSeven z) (rightPolynomial g l i j) = level z-rightForm g l i j z := by
  refine ⟨slack_degree _ _ _ (gap_degree _ _ _ _ _ _) (gap_degree _ _ _ _ _ _),
    slack_degree _ _ _ (gap_degree _ _ _ _ _ _) (gap_degree _ _ _ _ _ _),?_⟩
  intro z
  cases i <;> cases j <;>
    simp [evalSeven,leftPolynomial,rightPolynomial,slackP,xp,yp,gapP,wp,rp,child,leftForm,rightForm,
      point,midPair,forward,reverse,rootWeight,response,midTable]

#print axioms exact_profile_polynomial_degree
end
end O34
