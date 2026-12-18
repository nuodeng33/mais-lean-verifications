import O53GaussianTrainingRoom

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {G : Type*} [Group G] [Fintype G]

noncomputable def localMotionSeed (u : RawTriple G) (r C : ℝ) : Set (RawTriple G) :=
  Metric.ball u (r/2) ∩ {w | ‖embedRawTriple w‖ < C}

noncomputable def standardMotionCore (u : RawTriple G) (r C s : ℝ) : Set (RawTriple G) :=
  (fun z : RawTriple G => s⁻¹ • z) ⁻¹' localMotionSeed u r C

private theorem embed_cont : Continuous (embedRawTriple (G:=G)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × G => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases a : i.1 = 0
  · simpa only [a,if_true,Function.comp_def] using (continuous_apply i.2).comp continuous_fst
  · by_cases b : i.1 = 1
    · simpa only [a,b,if_true,if_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_fst.comp continuous_snd)
    · simpa only [a,b,if_true,if_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_snd.comp continuous_snd)

theorem core_open (u : RawTriple G) (r C s : ℝ) :
    IsOpen (standardMotionCore u r C s) := by
  have nc : Continuous (fun w : RawTriple G => ‖embedRawTriple w‖) :=
    (embed_cont (G:=G)).norm
  have cc : Continuous (fun _ : RawTriple G => C) := continuous_const
  have oc : IsOpen {w : RawTriple G | ‖embedRawTriple w‖ < C} := isOpen_lt nc cc
  have ob : IsOpen (Metric.ball u (r/2)) := Metric.isOpen_ball
  have opened : IsOpen (localMotionSeed u r C) := ob.inter oc
  have cont : Continuous (fun z : RawTriple G => s⁻¹ • z) := (continuous_const : Continuous (fun _ : RawTriple G => s⁻¹)).smul (continuous_id : Continuous (fun z : RawTriple G => z))
  change IsOpen ((fun z : RawTriple G => s⁻¹ • z) ⁻¹' localMotionSeed u r C)
  exact IsOpen.preimage cont opened

theorem core_nonempty (u : RawTriple G) (r C s : ℝ) (hr : 0<r)
    (hs : 0<s) (hc : ‖embedRawTriple u‖ < C) :
    (standardMotionCore u r C s).Nonempty := by
  refine ⟨s • u,?_⟩
  change s⁻¹ • (s • u) ∈ localMotionSeed u r C
  rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  exact ⟨Metric.mem_ball_self (half_pos hr),hc⟩

theorem norm_scaled (a : ℝ) (w : RawTriple G) (ha : 0 < a) :
    ‖embedRawTriple (a • w)‖ = a * ‖embedRawTriple w‖ := by
  have hed : embedRawTriple (a • w) = a • embedRawTriple w := by
    ext i
    rcases i with ⟨i,j⟩
    fin_cases i <;> rfl
  rw [hed,norm_smul,Real.norm_eq_abs,abs_of_pos ha]

theorem motion_member (U : Set (RawTriple G))
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (u w y : RawTriple G) (r C s B τ : ℝ)
    (hs : 0<s) (hτ : 0<τ) (hB : 0≤B)
    (within : Metric.ball u r ⊆ U) (hw : w∈localMotionSeed u r C)
    (small : 8 * B * (τ*s*C)^2 / τ ≤ τ*s*(r/2))
    (walk : ‖embedRawTriple y - embedRawTriple ((τ*s) • w)‖ ≤
       8*B*‖embedRawTriple ((τ*s) • w)‖^2/τ) : y∈U := by
  have ha : 0 < τ*s := mul_pos hτ hs
  have nw : ‖embedRawTriple w‖ < C := hw.2
  have normx : ‖embedRawTriple ((τ*s) • w)‖ ≤ τ*s*C := by
    rw [norm_scaled _ _ ha]
    exact mul_le_mul_of_nonneg_left nw.le ha.le
  have d : ‖embedRawTriple y - embedRawTriple ((τ*s) • w)‖ ≤ τ*s*(r/2) :=
    (walk.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) normx 2) (by positivity)) hτ.le)).trans small
  exact quadratic_motion_stays_in_room U hom u w y (τ*s) r ha within hw.1 d

theorem stable_standardized_core (U : Set (RawTriple G)) (ho : IsOpen U)
    (hne : U.Nonempty)
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (B : ℝ) (hB : 0≤B) :
    ∃ S : Set (RawTriple G), IsOpen S ∧ S.Nonempty ∧
      ∀ τ : ℝ, 0 < τ → ∀ x ∈ scaleTriple τ '' S, ∀ y : RawTriple G,
        ‖embedRawTriple y - embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ →
        y ∈ U := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp ho u hu
  let C := ‖embedRawTriple u‖ + 1
  have Cpos : ‖embedRawTriple u‖ < C := lt_add_one _
  obtain ⟨s,hs,_,small⟩ := choose_one_shrink_for_all_positive_initialization_scales B C
    (r/2) 1 hB (half_pos hr) zero_lt_one
  let S := standardMotionCore u r C s
  refine ⟨S,core_open u r C s,core_nonempty u r C s hr hs Cpos,?_⟩
  intro τ hτ x hx y walk
  rcases hx with ⟨z,hz,rfl⟩
  let w : RawTriple G := s⁻¹ • z
  have hw : w ∈ localMotionSeed u r C := hz
  have xeq : scaleTriple τ z = (τ*s) • w := by
    change τ • z = (τ*s) • (s⁻¹ • z)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  rw [xeq] at walk
  exact motion_member U hom u w y r C s B τ hs hτ hB within hw (small τ hτ) walk

#print axioms stable_standardized_core
end MAIS.O53
