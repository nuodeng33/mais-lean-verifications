import O53AnchorUniformNeighborhood
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

/-- The original anchor's local perturbation bound is independent of
the multiplication table. Its output channel is identically zero. -/
theorem paired_anchor_gradient_uniform (a b i j k : G) (s : ℝ) (hs : |s| ≤ 1)
    (w : JointPhysicalRaw G) (hd : ‖w-pairedAnchor a b s‖ ≤ 1) :
    ‖packedMarginGradient w i j k -
      packedMarginGradient (pairedAnchor a b s) i j k‖ ≤
      56 * ‖w-pairedAnchor a b s‖ := by
  let z := pairedAnchor a b s
  let d := ‖w-z‖
  have h₀ : 0 ≤ d := norm_nonneg _
  have h₁ : d ≤ 1 := hd
  have cz (r : G) : z ((2:Fin 3),r) = 0 := by simp [z,pairedAnchor]
  have yd : packedY z i j k = 0 := by simp [packedY,cz]
  have delta (v : Fin 3 × G) : |w v - z v| ≤ d := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w-z) v
  have dx : |packedX w i j - packedX z i j| ≤ 2*d := by
    unfold packedX
    rw [show w ((0:Fin 3),i) + w ((1:Fin 3),j) - (z ((0:Fin 3),i) + z ((1:Fin 3),j)) =
      (w ((0:Fin 3),i)-z ((0:Fin 3),i))+(w ((1:Fin 3),j)-z ((1:Fin 3),j)) by ring]
    exact (abs_add_le _ _).trans (by linarith [delta (0,i),delta (1,j)])
  have yw : |packedY w i j k| ≤ 2*d := by
    have h (r : G) : |w ((2:Fin 3),r)| ≤ d := by simpa [cz] using delta (2,r)
    unfold packedY
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [h (i*j),h k])
  have xz : |packedX z i j| ≤ 2 := by
    classical
    unfold packedX
    simp only [z,pairedAnchor,PiLp.add_apply,PiLp.single_apply,Prod.mk.injEq]
    have h01 : (0:Fin 3) ≠ 1 := by decide
    have h10 : (1:Fin 3) ≠ 0 := by decide
    simp only [h01,h10, true_and,false_and,ite_false,add_zero,zero_add]
    have hh : |(1:ℝ) + s| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    split <;> split <;> simp_all <;> linarith
  have xw : |packedX w i j| ≤ 4 := by
    have e : packedX w i j = (packedX w i j-packedX z i j)+packedX z i j := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have A : |2*packedX w i j*packedY w i j k| ≤ 16*d := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ (2*4)*(2*d) := mul_le_mul (by linarith) yw (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have Q : |(packedX w i j)^2-(packedX z i j)^2| ≤ 12*d := by
    rw [sq_sub_sq,abs_mul]
    have xx : |packedX w i j + packedX z i j| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith)
    calc
      _ ≤ 6*(2*d) := mul_le_mul xx dx (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  change ‖packedMarginGradient w i j k - packedMarginGradient z i j k‖ ≤ 56*d
  unfold packedMarginGradient
  simp only [yd,mul_zero]
  rw [show
      EuclideanSpace.single ((0:Fin 3),i) (2 * packedX w i j * packedY w i j k) +
      EuclideanSpace.single ((1:Fin 3),j) (2 * packedX w i j * packedY w i j k) +
      EuclideanSpace.single ((2:Fin 3),i*j) (packedX w i j ^ 2) +
      EuclideanSpace.single ((2:Fin 3),k) (-packedX w i j ^ 2) -
      (EuclideanSpace.single ((0:Fin 3),i) 0 + EuclideanSpace.single ((1:Fin 3),j) 0 +
        EuclideanSpace.single ((2:Fin 3),i*j) (packedX z i j ^ 2) +
        EuclideanSpace.single ((2:Fin 3),k) (-packedX z i j ^ 2)) =
      EuclideanSpace.single ((0:Fin 3),i) (2 * packedX w i j * packedY w i j k) +
      EuclideanSpace.single ((1:Fin 3),j) (2 * packedX w i j * packedY w i j k) +
      EuclideanSpace.single ((2:Fin 3),i*j) (packedX w i j ^ 2-packedX z i j ^ 2) +
      EuclideanSpace.single ((2:Fin 3),k) (-(packedX w i j ^ 2-packedX z i j ^ 2)) by
        ext v
        simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.single_apply]
        split_ifs <;> ring]
  refine (norm_add_le _ _).trans ?_
  let v0 : JointPhysicalRaw G := EuclideanSpace.single ((0:Fin 3),i) (2*packedX w i j*packedY w i j k)
  let v1 : JointPhysicalRaw G := EuclideanSpace.single ((1:Fin 3),j) (2*packedX w i j*packedY w i j k)
  let v2 : JointPhysicalRaw G := EuclideanSpace.single ((2:Fin 3),i*j) (packedX w i j^2-packedX z i j^2)
  let v3 : JointPhysicalRaw G := EuclideanSpace.single ((2:Fin 3),k) (-(packedX w i j^2-packedX z i j^2))
  change ‖v0+v1+v2‖ + ‖v3‖ ≤ 56*d
  have L := (norm_add_le (v0+v1) v2).trans (add_le_add (norm_add_le v0 v1) (le_refl ‖v2‖))
  apply (add_le_add L (le_refl ‖v3‖)).trans
  simp only [v0,v1,v2,v3, PiLp.norm_single, Real.norm_eq_abs,abs_neg]
  linarith only [A,Q]
def uniformAnchorRadius (n : ℕ) : ℝ :=
  ((1 / (2*((n:ℝ)+1))) / ((n:ℝ)+1)^3) / 56

theorem uniformAnchorRadius_pos (n : ℕ) : 0 < uniformAnchorRadius n := by
  unfold uniformAnchorRadius
  positivity

theorem paired_anchor_neighborhoods_by_order :
    let r := uniformAnchorRadius (Fintype.card G)
    
      ∀ (q : G → G → G → ℝ) (zp zm : G → G → JointPhysicalRaw G),
      (∀ a b, ‖zp a b - pairedAnchor a b 1‖ < r ∧
        ‖zm a b - pairedAnchor a b (-1)‖ < r) →
      3 * wrongSq q ≤ ∑ a : G, ∑ b : G, (‖weightedMargins q (zp a b)‖^2 +
        ‖weightedMargins q (zm a b)‖^2) := by
  classical
  let n : ℝ := Fintype.card G
  have hn : 0 ≤ n := by positivity
  have hnp : 0 < n+1 := by positivity
  let ε : ℝ := (1 / (2*(n+1))) / (n+1)^3
  have hε : 0 < ε := by dsimp [ε]; positivity
  intro r q zp zm H
  have hr : r = ε/56 := rfl
  have rle : r ≤ 1 := by
    have h₂ : 1 ≤ 2*(n+1) := by linarith
    have h₃ : 1 ≤ (n+1)^3 := one_le_pow₀ (by linarith)
    have h₄ : 1 / (2*(n+1)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using h₂)
    have h₅ : ε ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hr]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  apply paired_anchor_perturbed_gram
  change _ ≤ wrongSq q
  let S := Real.sqrt (wrongSq q)
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S^2 = wrongSq q := Real.sq_sqrt (wrongSq_nonneg _)
  let η := S / (2*(n+1))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have herr (a b : G) (s : ℝ) (hs : |s| ≤ 1) (w : JointPhysicalRaw G)
      (hw : ‖w-pairedAnchor a b s‖ < r) :
      ‖weightedMargins q (pairedAnchor a b s) - weightedMargins q w‖^2 ≤ η^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hη).mpr
    apply (anchor_response_error q (pairedAnchor a b s) w ε hε.le (fun a_1 b_1 c => by
      rw [norm_sub_rev]
      refine (paired_anchor_gradient_uniform a b a_1 b_1 c s hs w (hw.le.trans rle)).trans ?_
      have he := mul_le_mul_of_nonneg_left hw.le (show (0:ℝ) ≤ 56 by norm_num)
      rw [hr] at he
      linarith)).trans
    change n^3 * (S * ε) ≤ η
    have Hn : n^3 ≤ (n+1)^3 := by gcongr; linarith
    calc
      _ ≤ (n+1)^3 * (S * ε) := mul_le_mul_of_nonneg_right Hn (by positivity)
      _ = _ := by
        dsimp [ε,η]; field_simp
  have hb : 2*(n*η)^2 ≤ wrongSq q := by
    have h1 : n*η ≤ S/2 := by
      calc
        _ ≤ (n+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη
        _ = _ := by dsimp [η]; field_simp
    have h2 := (sq_le_sq₀ (mul_nonneg hn hη) (by positivity : 0 ≤ S/2)).mpr h1
    nlinarith
  calc
    _ ≤ ∑ _a : G, ∑ _b : G, (η^2+η^2) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact add_le_add (herr a b 1 (by norm_num) _ (H a b).1) (herr a b (-1) (by norm_num) _ (H a b).2)
    _ = 2*(n*η)^2 := by simp [Finset.sum_const,nsmul_eq_mul,n]; ring
    _ ≤ _ := hb

#print axioms paired_anchor_neighborhoods_by_order
#print axioms paired_anchor_gradient_uniform
end
end MAIS.O53
