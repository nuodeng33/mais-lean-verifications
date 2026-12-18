import O53AnchorPerturbation
open scoped BigOperators Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]
omit [Fintype G] [DecidableEq G] [Mul G] in
private theorem coord_cont (i : Fin 3 × G) :
    Continuous (fun z : JointPhysicalRaw G => z i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × G => ℝ) i).continuous

theorem packed_margin_gradient_continuous (a b c : G) :
    Continuous (fun z : JointPhysicalRaw G => packedMarginGradient z a b c) := by
  unfold packedMarginGradient packedX packedY
  simp only
  have hsingle (i : Fin 3 × G) : Continuous (EuclideanSpace.single i : ℝ → JointPhysicalRaw G) := by
    have H : Continuous (fun t : ℝ => t • (EuclideanSpace.single i (1 : ℝ) : JointPhysicalRaw G)) :=
      continuous_id.smul continuous_const
    have e : (fun t : ℝ => t • (EuclideanSpace.single i (1 : ℝ) : JointPhysicalRaw G)) =
        EuclideanSpace.single i := by
      funext t
      ext j
      by_cases e : i = j <;> simp [e]
    rwa [e] at H
  have X := (coord_cont ((0 : Fin 3),a)).add (coord_cont ((1 : Fin 3),b))
  have Y := (coord_cont ((2 : Fin 3),a*b)).sub (coord_cont ((2 : Fin 3),c))
  have A := (continuous_const (y := (2:ℝ))).mul X |>.mul Y
  exact (((hsingle _).comp A).add ((hsingle _).comp A)).add
    ((hsingle _).comp (X.pow 2)) |>.add ((hsingle _).comp (X.pow 2).neg)

theorem margin_uniform_ball (z : JointPhysicalRaw G) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ w : JointPhysicalRaw G, ‖w-z‖ < δ → ∀ a b c : G,
      ‖packedMarginGradient w a b c - packedMarginGradient z a b c‖ < ε := by
  have H : ∀ᶠ w in 𝓝 z, ∀ a b c : G,
      ‖packedMarginGradient w a b c - packedMarginGradient z a b c‖ < ε := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      Filter.eventually_all.mpr fun c => ?_
    have hc : ContinuousAt (fun w => ‖packedMarginGradient w a b c -
        packedMarginGradient z a b c‖) z :=
      ((packed_margin_gradient_continuous a b c).sub continuous_const).norm.continuousAt
    exact hc.eventually_lt continuousAt_const (by simpa using he)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp H
  exact ⟨δ,hδ,fun w hw => h (by simpa [Metric.mem_ball,dist_eq_norm] using hw)⟩

def wrongSq (q : G → G → G → ℝ) : ℝ :=
  ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b), (q a b c)^2

theorem wrongSq_nonneg (q : G → G → G → ℝ) : 0 ≤ wrongSq q := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_wrong_le (q : G → G → G → ℝ) (a b c : G) (hc : c ≠ a*b) :
    |q a b c| ≤ Real.sqrt (wrongSq q) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (wrongSq_nonneg q)]
  have h₁ : (q a b c)^2 ≤ ∑ j ∈ Finset.univ.erase (a*b), (q a b j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (q a b j))
      (Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩)
  have h₂ : (∑ j ∈ Finset.univ.erase (a*b), (q a b j)^2) ≤
      ∑ b' : G, ∑ c' ∈ Finset.univ.erase (a*b'), (q a b' c')^2 :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg (q a j k))
      (Finset.mem_univ b)
  have h₃ : (∑ b' : G, ∑ c' ∈ Finset.univ.erase (a*b'), (q a b' c')^2) ≤ wrongSq q :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => sq_nonneg (q i j k)) (Finset.mem_univ a)
  exact h₁.trans (h₂.trans h₃)


theorem anchor_response_error (q : G → G → G → ℝ) (z w : JointPhysicalRaw G)
    (ε : ℝ) (hε : 0 ≤ ε) (H : ∀ a b c : G,
      ‖packedMarginGradient z a b c - packedMarginGradient w a b c‖ ≤ ε) :
    ‖weightedMargins q z - weightedMargins q w‖ ≤
      (Fintype.card G : ℝ)^3 * (Real.sqrt (wrongSq q) * ε) := by
  unfold weightedMargins
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a : G, ∑ b : G, (Fintype.card G : ℝ) * (Real.sqrt (wrongSq q) * ε) := by
      apply Finset.sum_le_sum
      intro a _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _c ∈ Finset.univ.erase (a*b), (Real.sqrt (wrongSq q) * ε) := by
          apply Finset.sum_le_sum
          intro c hc
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (abs_wrong_le q a b c (Finset.ne_of_mem_erase hc))
            (H a b c) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

theorem paired_anchor_neighborhoods :
    ∃ rp rm : G → G → ℝ, (∀ a b, 0 < rp a b ∧ 0 < rm a b) ∧
      ∀ (q : G → G → G → ℝ) (zp zm : G → G → JointPhysicalRaw G),
      (∀ a b, ‖zp a b - pairedAnchor a b 1‖ < rp a b ∧
        ‖zm a b - pairedAnchor a b (-1)‖ < rm a b) →
      3 * wrongSq q ≤ ∑ a : G, ∑ b : G, (‖weightedMargins q (zp a b)‖^2 +
        ‖weightedMargins q (zm a b)‖^2) := by
  classical
  let n : ℝ := Fintype.card G
  have hn : 0 ≤ n := by positivity
  have hnp : 0 < n+1 := by positivity
  let ε : ℝ := (1 / (2*(n+1))) / (n+1)^3
  have hε : 0 < ε := by dsimp [ε]; positivity
  choose r hr hL using fun z : JointPhysicalRaw G => margin_uniform_ball z ε hε
  refine ⟨fun a b => r (pairedAnchor a b 1),fun a b => r (pairedAnchor a b (-1)),
    fun a b => ⟨hr _,hr _⟩,fun q zp zm H => ?_⟩
  apply paired_anchor_perturbed_gram
  change _ ≤ wrongSq q
  let S := Real.sqrt (wrongSq q)
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S^2 = wrongSq q := Real.sq_sqrt (wrongSq_nonneg _)
  let η := S / (2*(n+1))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have herr (z w : JointPhysicalRaw G) (hw : ‖w-z‖ < r z) :
      ‖weightedMargins q z - weightedMargins q w‖^2 ≤ η^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hη).mpr
    apply (anchor_response_error q z w ε hε.le (fun a b c => by
      rw [norm_sub_rev]; exact (hL z w hw a b c).le)).trans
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
      exact add_le_add (herr _ _ (H a b).1) (herr _ _ (H a b).2)
    _ = 2*(n*η)^2 := by simp [Finset.sum_const,nsmul_eq_mul,n]; ring
    _ ≤ _ := hb

#print axioms paired_anchor_neighborhoods
#print axioms margin_uniform_ball
#print axioms anchor_response_error
end
end MAIS.O53
