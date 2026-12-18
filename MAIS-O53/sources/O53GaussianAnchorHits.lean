import O53EarlyAnchorMotion
import O53GaussianPopulationCore
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace MAIS.O53
noncomputable section
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem anchor_embed_cont : Continuous (embedRawTriple (G:=G)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × G => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases a : i.1 = 0
  · simpa only [a,ite_true,Function.comp_def] using (continuous_apply i.2).comp continuous_fst
  · by_cases b : i.1 = 1
    · simpa only [a,b,ite_true,ite_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_fst.comp continuous_snd)
    · simpa only [a,b,ite_true,ite_false,Function.comp_def, show (1:Fin 3) ≠ 0 by decide] using (continuous_apply i.2).comp (continuous_snd.comp continuous_snd)

private theorem anchor_embed_surj : Function.Surjective (embedRawTriple (G:=G)) := by
  intro y
  refine ⟨(fun i => y ((0 : Fin 3),i), fun i => y ((1 : Fin 3),i),
    fun i => y ((2 : Fin 3),i)),?_⟩
  ext j
  rcases j with ⟨k,i⟩
  fin_cases k <;> rfl

theorem paired_anchor_norm_pos (a b : G) (s : ℝ) : 0 < ‖pairedAnchor a b s‖ := by
  apply norm_pos_iff.mpr
  intro H
  have e := congrArg (fun z : JointPhysicalRaw G => z ((0 : Fin 3),a)) H
  norm_num [pairedAnchor,PiLp.single_apply] at e

def anchorBirthCore (y : JointPhysicalRaw G) (r C : ℝ) : Set (RawTriple G) :=
  {x | ‖embedRawTriple x-y‖ < r ∧ 0 < ‖embedRawTriple x‖ ∧ ‖embedRawTriple x‖ < C}

theorem anchorBirthCore_open (y : JointPhysicalRaw G) (r C : ℝ) :
    IsOpen (anchorBirthCore y r C) := by
  have h := (anchor_embed_cont (G:=G)).norm
  have H : Continuous (fun x : RawTriple G => ‖embedRawTriple x-y‖) :=
    (anchor_embed_cont.sub continuous_const).norm
  have a : IsOpen {x : RawTriple G | ‖embedRawTriple x-y‖ < r} :=
    isOpen_lt H continuous_const
  have b : IsOpen {x : RawTriple G | 0 < ‖embedRawTriple x‖} :=
    isOpen_lt continuous_const h
  have c : IsOpen {x : RawTriple G | ‖embedRawTriple x‖ < C} :=
    isOpen_lt h continuous_const
  exact a.inter (b.inter c)

theorem anchorBirthCore_nonempty (y : JointPhysicalRaw G) (r C : ℝ) (hr : 0 < r)
    (hy : 0 < ‖y‖) (hc : ‖y‖ < C) : (anchorBirthCore y r C).Nonempty := by
  obtain ⟨x,hx⟩ := anchor_embed_surj y
  exact ⟨x,by simp [anchorBirthCore,hx,hr, (norm_pos_iff.mp hy), hc]⟩

/-- An actual product Gaussian bound for simultaneous occupancy of any
finite family of standardized open cores, even when the cores overlap. -/
theorem gaussian_all_core_hits {I : Type*} [Fintype I] [Nonempty I]
    (S : I → Set (RawTriple G)) (ho : ∀ j, IsOpen (S j)) (hne : ∀ j, (S j).Nonempty) :
    ∃ α > (0:ℝ), ∃ p : I → ℝ, (∀ j, 0 < p j) ∧
      ∀ τ : ℝ, τ ≠ 0 → ∀ m : ℕ, 0 < m →
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
        {x | ∃ j, coreHitCount (scaleTriple τ '' S j) m x < m*α} ≤
          ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) := by
  choose p hp H using fun j => scaled_core_standard_hit_rate_has_uniform_finite_width_bound
    (ho j) (hne j)
  obtain ⟨j₀,hmin⟩ := Finite.exists_min p
  refine ⟨p j₀/2,div_pos (hp j₀) (by norm_num),p,hp,?_⟩
  intro τ hτ m hm
  let μ := independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m
  let A (j : I) := {x | coreHitCount (scaleTriple τ '' S j) m x < (m:ℝ)*p j/2}
  calc
    _ ≤ μ (⋃ j, A j) := by
      apply measure_mono
      rintro x ⟨j,hj⟩
      apply Set.mem_iUnion.mpr ⟨j,?_⟩
      exact hj.trans_le (by
        change (m:ℝ)*(p j₀/2) ≤ (m:ℝ)*p j/2
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmin j) (by norm_num)) (by positivity))
    _ ≤ ∑ j, μ (A j) := by simpa only [tsum_fintype] using measure_iUnion_le (μ:=μ) A
    _ ≤ _ := Finset.sum_le_sum (fun j _ => H j τ hτ m hm)

private theorem embed_scaleTriple (τ : ℝ) (x : RawTriple G) :
    embedRawTriple (scaleTriple τ x) = τ • embedRawTriple x := by
  ext j
  rcases j with ⟨k,i⟩
  fin_cases k <;> rfl

theorem scaled_anchor_birth_coordinates (τ : ℝ) (hτ : τ ≠ 0)
    (y : JointPhysicalRaw G) (r C : ℝ) {x : RawTriple G}
    (h : x ∈ scaleTriple τ '' anchorBirthCore y r C) :
    let z := τ⁻¹ • embedRawTriple x
    0 < ‖z‖ ∧ ‖z‖ < C ∧ ‖z-y‖ < r := by
  obtain ⟨u,hu,rfl⟩ := h
  dsimp
  rw [embed_scaleTriple,smul_smul,inv_mul_cancel₀ hτ,one_smul]
  exact ⟨hu.2.1,hu.2.2,hu.1⟩

def anchorHitSet {X : Type*} (S : Set X) (m : ℕ) (x : Fin m → X) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => x i ∈ S)

theorem core_count_is_filtered_card {X : Type*} [MeasurableSpace X]
    (S : Set X) (m : ℕ) (x : Fin m → X) :
    coreHitCount S m x = ((anchorHitSet S m x).card : ℝ) := by
  classical
  unfold anchorHitSet
  rw [Finset.card_filter]
  push_cast
  unfold coreHitCount coreIndicator
  simp [Finset.sum_apply,Set.indicator]

def pairedBirthFamily (rp rm : G → G → ℝ) (C : ℝ) (j : G × G × Bool) :
    Set (RawTriple G) :=
  if j.2.2 then anchorBirthCore (pairedAnchor j.1 j.2.1 1) (rp j.1 j.2.1) C
  else anchorBirthCore (pairedAnchor j.1 j.2.1 (-1)) (rm j.1 j.2.1) C

theorem gaussian_paired_birth_hits (rp rm : G → G → ℝ) (C : ℝ)
    (hr : ∀ a b, 0 < rp a b ∧ 0 < rm a b)
    (hC : ∀ a b : G, ‖pairedAnchor a b 1‖ < C ∧ ‖pairedAnchor a b (-1)‖ < C) :
    ∃ α > (0:ℝ), ∃ p : G × G × Bool → ℝ, (∀ j, 0 < p j) ∧
      ∀ τ : ℝ, τ ≠ 0 → ∀ m : ℕ, 0 < m →
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
        {x | ∃ j, coreHitCount (scaleTriple τ '' pairedBirthFamily rp rm C j) m x < m*α} ≤
          ∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j)) := by
  apply gaussian_all_core_hits
  · rintro ⟨a,b,s⟩
    cases s <;> simp [pairedBirthFamily,anchorBirthCore_open]
  · rintro ⟨a,b,s⟩
    cases s
    · exact anchorBirthCore_nonempty _ _ _ (hr a b).2 (paired_anchor_norm_pos _ _ _) (hC a b).2
    · exact anchorBirthCore_nonempty _ _ _ (hr a b).1 (paired_anchor_norm_pos _ _ _) (hC a b).1

#print axioms gaussian_paired_birth_hits
#print axioms scaled_anchor_birth_coordinates
#print axioms core_count_is_filtered_card
#print axioms gaussian_all_core_hits
#print axioms anchorBirthCore_nonempty
end
end MAIS.O53
