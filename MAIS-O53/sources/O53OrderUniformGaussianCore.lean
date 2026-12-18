import O53EarlyGramAllWidths
import O53OrderUniformAnchorRadius
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option maxHeartbeats 1000000
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def scalarAnchorProb (ε : ℝ) : ℝ≥0∞ :=
  min (gaussianReal 0 1 (Ioo (-ε) ε))
    (min (gaussianReal 0 1 (Ioo (1-ε) (1+ε)))
         (gaussianReal 0 1 (Ioo (-1-ε) (-1+ε))))

theorem scalarAnchorProb_pos (ε : ℝ) (h : 0 < ε) : 0 < scalarAnchorProb ε := by
  have pos (c : ℝ) : 0 < gaussianReal 0 1 (Ioo (c-ε) (c+ε)) := by
    apply pos_iff_ne_zero.mpr
    intro H
    have hp := IsOpen.measure_pos (volume : Measure ℝ) isOpen_Ioo
      (show (Ioo (c-ε) (c+ε)).Nonempty from ⟨c,by constructor <;> linarith⟩)
    exact hp.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero H)
  exact lt_min (by simpa using pos 0) (lt_min (pos 1) (pos (-1)))

def orderAnchorEps (n : ℕ) : ℝ := (uniformAnchorRadius n / 2) / (6*(n:ℝ)+2)
def orderAnchorProb (n : ℕ) : ℝ≥0∞ := scalarAnchorProb (orderAnchorEps n) ^ (3*n)

theorem orderAnchorEps_pos (n : ℕ) : 0 < orderAnchorEps n :=
  div_pos (half_pos (uniformAnchorRadius_pos n)) (by positivity)

theorem orderAnchorProb_pos (n : ℕ) : 0 < orderAnchorProb n :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (scalarAnchorProb_pos _ (orderAnchorEps_pos n)).ne')

private theorem anchor_coord_values (a b : G) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (v : Fin 3 × G) :
    pairedAnchor a b s v = 0 ∨ pairedAnchor a b s v = 1 ∨ pairedAnchor a b s v = -1 := by
  rcases v with ⟨k,i⟩
  rcases hs with h|h <;> subst s <;> fin_cases k <;> by_cases ha : i = a <;> by_cases hb : i = b <;> simp [pairedAnchor,PiLp.single_apply,ha,hb] <;> tauto

private theorem scalarProb_le_at_anchor (a b : G) (s ε : ℝ) (hs : s = 1 ∨ s = -1)
    (v : Fin 3 × G) :
    scalarAnchorProb ε ≤
      gaussianReal 0 1 (Ioo (pairedAnchor a b s v-ε) (pairedAnchor a b s v+ε)) := by
  rcases anchor_coord_values a b s hs v with h | h | h <;> rw [h]
  · simpa [scalarAnchorProb,zero_sub,zero_add] using
      (min_le_left (gaussianReal 0 1 (Ioo (-ε) ε))
        (min (gaussianReal 0 1 (Ioo (1-ε) (1+ε))) (gaussianReal 0 1 (Ioo (-1-ε) (-1+ε)))))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem order_anchor_core_measure (a b : G) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    orderAnchorProb (Fintype.card G) ≤
    originalIndependentGaussianTriple (G:=G) 1
      (anchorBirthCore (pairedAnchor a b s) (uniformAnchorRadius (Fintype.card G)/2) 3) := by
  classical
  let n := Fintype.card G
  let r := uniformAnchorRadius n / 2
  let ε := orderAnchorEps n
  let y := pairedAnchor a b s
  let U (j : Fin 3) : Set (G → ℝ) := univ.pi (fun i => Ioo (y (j,i)-ε) (y (j,i)+ε))
  let q := scalarAnchorProb ε
  have hε : 0 < ε := orderAnchorEps_pos n
  have rr : 0 < r := half_pos (uniformAnchorRadius_pos n)
  have rrsmall : uniformAnchorRadius n < 1 := by
    have h : 1 ≤ (n:ℝ)+1 := by
      have hnn : 0 ≤ (n:ℝ) := by positivity
      linarith
    have h' : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ h
    have ha : 1/(2*((n:ℝ)+1)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hb : (1/(2*((n:ℝ)+1)))/((n:ℝ)+1)^3 ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    change ((1/(2*((n:ℝ)+1)))/((n:ℝ)+1)^3)/56 < 1
    exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)
  have rsmall : r < 1 := by dsimp [r]; linarith
  have hεr : ε*(3*(n:ℝ)+1) = r/2 := by
    change r/(6*(n:ℝ)+2)*(3*(n:ℝ)+1)=_
    field_simp [show (6*(n:ℝ)+2) ≠ 0 by positivity]
    <;> ring
  have hcover : (U 0).prod ((U 1).prod (U 2)) ⊆ anchorBirthCore y r 3 := by
    intro x hx
    let z := embedRawTriple x
    have hxv (v : Fin 3 × G) : |(z-y) v| ≤ ε := by
      rcases v with ⟨j,i⟩
      have eq (v : ℝ) (hv : v ∈ Ioo (y (j,i)-ε) (y (j,i)+ε)) :
          |v-y (j,i)| ≤ ε := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
      fin_cases j
      · exact eq _ (hx.1 i (mem_univ i))
      · exact eq _ (hx.2.1 i (mem_univ i))
      · exact eq _ (hx.2.2 i (mem_univ i))
    have hsums : ‖z-y‖^2 ≤ (3*(n:ℝ))*ε^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _v : Fin 3 × G, ε^2 := Finset.sum_le_sum (fun v _ =>
          by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε.le).mpr (hxv v))
        _ = _ := by simp [n, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
    have heN : 0 ≤ 3*(n:ℝ) := by positivity
    have hsq : (3*(n:ℝ))*ε^2 ≤ (r/2)^2 := by
      rw [← hεr, mul_pow]
      rw [mul_comm (ε^2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
      nlinarith [sq_nonneg (3*(n:ℝ))]
    have hdist : ‖z-y‖ ≤ r/2 :=
      (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (hsums.trans hsq)
    have hlo : 1 ≤ ‖y‖ := by
      simpa [y, pairedAnchor, PiLp.single_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le y ((0:Fin 3),a)
    have hss : |s| ≤ 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
    have hhi : ‖y‖ ≤ 2 := by
      refine (norm_add_le (EuclideanSpace.single ((0:Fin 3),a) 1)
        (EuclideanSpace.single ((1:Fin 3),b) s)).trans ?_
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one]
      linarith
    have hdiff := (abs_le.mp (abs_norm_sub_norm_le z y))
    exact ⟨by linarith,by linarith [hdiff.1],by linarith [hdiff.2]⟩
  have lower (j : Fin 3) : q^n ≤ gaussianChannel (G:=G) 1 (U j) := by
    unfold gaussianChannel U
    rw [Measure.pi_pi]
    calc
      q^n = ∏ _ : G, q := by simp [n]
      _ ≤ _ := Finset.prod_le_prod' (fun i _ => scalarProb_le_at_anchor a b s ε hs (j,i))
  change q^(3*n) ≤ _
  refine le_trans ?_ (measure_mono hcover)
  rw [originalIndependentGaussianTriple]
  change q^(3*n) ≤ ((gaussianChannel (G:=G) 1).prod ((gaussianChannel 1).prod (gaussianChannel 1)))
    (U 0 ×ˢ (U 1 ×ˢ U 2))
  letI : IsProbabilityMeasure (gaussianChannel (G:=G) 1) := by
    unfold gaussianChannel
    infer_instance
  rw [Measure.prod_prod, Measure.prod_prod, Nat.mul_comm 3 n, pow_mul]
  simp only [pow_succ, pow_zero, one_mul]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul' (lower 0) (mul_le_mul' (lower 1) (lower 2))
#print axioms order_anchor_core_measure
#print axioms orderAnchorProb_pos
end
end MAIS.O53
