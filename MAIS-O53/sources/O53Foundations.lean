import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace MAIS.O53

/-- Local scalar part of the cubic margin: x = u(a)+v(b), y = w(ab)-w(c). -/
def margin (x y : ℝ) : ℝ := x^2*y

structure Neuron (G : Type*) where
  u : G → ℝ
  v : G → ℝ
  w : G → ℝ

def logit {G : Type*} {m : ℕ} (θ : Fin m → Neuron G) (a b c : G) : ℝ :=
  ∑ i, margin ((θ i).u a + (θ i).v b) ((θ i).w c)

/-- No averaging or width factor in the logits (§2.1). -/
theorem logit_exact {G : Type*} {m : ℕ} (θ : Fin m → Neuron G) (a b c : G) :
    logit θ a b c = ∑ i, ((θ i).u a + (θ i).v b)^2 * (θ i).w c := rfl

theorem logit_margin_exact {G : Type*} [Mul G] {m : ℕ}
    (θ : Fin m → Neuron G) (a b c : G) :
    logit θ a b (a*b) - logit θ a b c =
      ∑ i, margin ((θ i).u a+(θ i).v b) ((θ i).w (a*b)-(θ i).w c) := by
  unfold logit margin
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- The exact softmax and mean full-table loss from Eq. (2.2). -/
noncomputable def scoreProb {G : Type*} [Fintype G] {m : ℕ}
    (θ : Fin m → Neuron G) (a b c : G) : ℝ :=
  Real.exp (logit θ a b c) / (∑ d, Real.exp (logit θ a b d))

noncomputable def loss {G : Type*} [Fintype G] [Mul G] {m : ℕ}
    (θ : Fin m → Neuron G) : ℝ :=
  -(∑ a : G, ∑ b : G, Real.log (scoreProb θ a b (a*b))) / (Fintype.card G : ℝ)^2

theorem marginDeriv_left (x x' y : ℝ) :
    HasDerivAt (fun t : ℝ => margin (t+x') y) (2*(x+x')*y) x := by
  unfold margin
  have h : HasDerivAt (fun t : ℝ => t+x') 1 x :=
    (hasDerivAt_add_const_iff x').2 (hasDerivAt_id x)
  convert HasDerivAt.mul_const (HasDerivAt.pow h 2) y using 1; ring

theorem marginDeriv_correct (x y y' : ℝ) :
    HasDerivAt (fun t : ℝ => margin x (t-y')) (x^2) y := by
  unfold margin
  have h : HasDerivAt (fun t : ℝ => t-y') 1 y :=
    (hasDerivAt_sub_const_iff y').2 (hasDerivAt_id y)
  convert HasDerivAt.const_mul (x^2) h using 1; ring

theorem marginDeriv_wrong (x y y' : ℝ) :
    HasDerivAt (fun t : ℝ => margin x (y'-t)) (-(x^2)) y := by
  unfold margin
  have h : HasDerivAt (fun t : ℝ => y'-t) (-1) y :=
    HasDerivAt.const_sub y' (hasDerivAt_id y)
  convert HasDerivAt.const_mul (x^2) h using 1; ring

/-- The four coordinate derivatives in PDF §4.2, ordered u(a), v(b), w(ab), w(c). -/
def gradSq (x y : ℝ) : ℝ := (2*x*y)^2 + (2*x*y)^2 + (x^2)^2 + (-(x^2))^2

theorem gradSq_exact (x y : ℝ) : gradSq x y = 8*x^2*y^2 + 2*x^4 := by
  unfold gradSq
  ring

/-- The exact 32/3 bound used in Lemma 4.1, with R the squared neuron norm. -/
theorem gradSq_upper (x y R : ℝ) (hxy : x^2+y^2 ≤ 2*R) :
    gradSq x y ≤ (32/3)*R^2 := by
  rw [gradSq_exact]
  have hmul := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxy)
  nlinarith only [hmul, sq_nonneg (3*x^2-4*R)]

/-- The polarization identity in §8.1 realizes xyz with two quadratic units. -/
theorem two_neuron_identity (x y z : ℝ) :
    margin (x+y) (z/4) + margin (x-y) (-z/4) = x*y*z := by
  unfold margin
  ring

/-- PDF Lemma 7.1 after normalizing the old squared norm to one:
    a, b are old/new projected squared norms; d is new squared norm. -/
theorem normalizedEnergyStability (a b d h : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1/10)
    (hd : (1-h)^2 ≤ d)
    (hab : |b-a| ≤ 2*h+h^2)
    (hd1 : |d-1| ≤ 2*h+h^2) :
    |b/d-a| ≤ (4*h+2*h^2)/(1-h)^2 ∧
    (4*h+2*h^2)/(1-h)^2 < 6*h := by
  have hd0 : 0 < (1-h)^2 := by
    apply sq_pos_of_ne_zero
    linarith
  have hdpos := lt_of_lt_of_le hd0 hd
  have hsum : |b-a*d| ≤ 4*h+2*h^2 := by
    calc
      |b-a*d| = |(b-a) - a*(d-1)| := by ring_nf
      _ ≤ |b-a| + |a*(d-1)| := by simpa using abs_sub_le (b-a) 0 (a*(d-1))
      _ = |b-a| + a*|d-1| := by rw [abs_mul, abs_of_nonneg ha]
      _ ≤ (2*h+h^2) + |d-1| := add_le_add hab (mul_le_of_le_one_left (abs_nonneg _) ha1)
      _ ≤ 4*h+2*h^2 := by linarith
  constructor
  · have heq : b/d-a = (b-a*d)/d := by
      field_simp [ne_of_gt hdpos]
    rw [heq, abs_div, abs_of_pos hdpos]
    exact (div_le_div_of_nonneg_right hsum hdpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hd0 hd)
  · apply (div_lt_iff₀ hd0).2
    have hcore : 0 < 2-14*h+6*h^2 := by nlinarith only [hh1, sq_nonneg h]
    nlinarith only [mul_pos hh hcore]

private theorem squaredNormDelta (x y h : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hh : 0 ≤ h)
    (hxy : |y-x| ≤ h) : |y^2-x^2| ≤ 2*h+h^2 := by
  have hupper := (abs_le.mp hxy).2
  have hsum : y+x ≤ 2+h := by linarith
  calc
    |y^2-x^2| = |(y-x)*(y+x)| := by ring_nf
    _ = |y-x| * (y+x) := by rw [abs_mul, abs_of_nonneg (add_nonneg hy hx)]
    _ ≤ h*(2+h) := mul_le_mul hxy hsum (by linarith) hh
    _ = 2*h+h^2 := by ring

/-- Lemma 7.1 in normalized norm coordinates. The assumptions are contraction and
    the two reverse-triangle bounds, not hypotheses on the learned trajectories. -/
theorem energyStability_normalizedNorms (p p' r' h : ℝ)
    (hp : 0 ≤ p) (hpp : 0 ≤ p') (hp1 : p ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1/10)
    (hproj : |p'-p| ≤ h) (hnorm : |r'-1| ≤ h) :
    0 < r' ∧ |p'^2/r'^2-p^2| ≤ (4*h+2*h^2)/(1-h)^2 ∧
    (4*h+2*h^2)/(1-h)^2 < 6*h := by
  have hrlo : 1-h ≤ r' := by linarith [(abs_le.mp hnorm).1]
  have hrp : 0 < r' := by linarith
  refine ⟨hrp, normalizedEnergyStability (p^2) (p'^2) (r'^2) h (sq_nonneg p) ?_ hh hh1 ?_ ?_ ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) (show 0 ≤ 1+p by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hrlo) (show 0 ≤ r'+(1-h) by linarith)]
  · exact squaredNormDelta p p' h hp hpp hp1 hh.le hproj
  · simpa using squaredNormDelta 1 r' h (by norm_num) hrp.le (by norm_num) hh.le hnorm

/-- Exact PDF Lemma 7.1 for the orthogonal projection onto a complete subspace. -/
theorem energyStability_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [CompleteSpace K] (z z' : E) (h : ℝ)
    (hz : z ≠ 0) (hh : 0 < h) (hh1 : h ≤ 1/10)
    (hd : ‖z'-z‖ ≤ h*‖z‖) :
    z' ≠ 0 ∧
    |‖K.starProjection z'‖^2 / ‖z'‖^2 - ‖K.starProjection z‖^2 / ‖z‖^2|
      ≤ (4*h+2*h^2)/(1-h)^2 ∧ (4*h+2*h^2)/(1-h)^2 < 6*h := by
  have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hproj :
      |‖K.starProjection z'‖/‖z‖ - ‖K.starProjection z‖/‖z‖| ≤ h := by
    rw [← sub_div, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    calc
      _ ≤ ‖K.starProjection z'-K.starProjection z‖ := abs_norm_sub_norm_le _ _
      _ = ‖K.starProjection (z'-z)‖ := by rw [map_sub]
      _ ≤ ‖z'-z‖ := K.norm_starProjection_apply_le _
      _ ≤ _ := hd
  have hnorm : |‖z'‖/‖z‖-1| ≤ h := by
    nth_rw 1 [← div_self hR.ne']
    rw [← sub_div, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact (abs_norm_sub_norm_le _ _).trans hd
  obtain ⟨hnp, hdiff, hstrict⟩ :=
    energyStability_normalizedNorms (‖K.starProjection z‖/‖z‖)
      (‖K.starProjection z'‖/‖z‖) (‖z'‖/‖z‖) h
      (by positivity) (by positivity)
      ((div_le_one₀ hR).mpr (K.norm_starProjection_apply_le z)) hh hh1 hproj hnorm
  have hz' : z' ≠ 0 := by
    intro he
    simp [he] at hnp
  have hstrong : (‖K.starProjection z'‖/‖z‖)^2 / (‖z'‖/‖z‖)^2 =
      ‖K.starProjection z'‖^2 / ‖z'‖^2 := by
    have hR' : ‖z'‖ ≠ 0 := (norm_pos_iff.mpr hz').ne'
    field_simp [hR.ne', hR']
  rw [hstrong, div_pow] at hdiff
  exact ⟨hz', hdiff, hstrict⟩

#print axioms energyStability_projection
#print axioms energyStability_normalizedNorms
#print axioms logit_margin_exact
#print axioms marginDeriv_left
#print axioms marginDeriv_correct
#print axioms marginDeriv_wrong
#print axioms normalizedEnergyStability
#print axioms gradSq_exact
#print axioms gradSq_upper
#print axioms two_neuron_identity
end MAIS.O53
