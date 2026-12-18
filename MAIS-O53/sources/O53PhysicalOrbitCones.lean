import O53GaussianMotionPopulation

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
variable {G : Type*} [Group G] [Fintype G] {I : Type*}

private theorem centerWeight_scale (c : ℝ) (x : G → ℝ) :
    centerWeight (c • x) = c • centerWeight x := by
  ext i
  change c*x i - (∑ j, c*x j)/(Fintype.card G : ℝ) =
    c*(x i - (∑ j, x j)/(Fintype.card G : ℝ))
  rw [← Finset.mul_sum,mul_div_assoc]
  ring

private theorem centeredTriple_scale (c : ℝ) (u v w : G → ℝ) (j : Fin 3) :
    centeredTriple (c • u) (c • v) (c • w) j = c • centeredTriple u v w j := by
  fin_cases j <;> simp [centeredTriple,centerWeight_scale]

private theorem scale_sq_norm (c : ℝ) (u : PhysicalWeights G) :
    ‖c • u‖^2 = c^2 * ‖u‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem original_totalEnergy_scale (c : ℝ) (u v w : G → ℝ) :
    totalEnergy (c • u) (c • v) (c • w) = c^2 * totalEnergy u v w := by
  unfold totalEnergy
  simp_rw [centeredTriple_scale,scale_sq_norm, ← Finset.mul_sum]

theorem original_blockEnergy_scale (U : Submodule ℝ (PhysicalWeights G))
    (c : ℝ) (u v w : G → ℝ) :
    blockEnergy U (c • u) (c • v) (c • w) = c^2 * blockEnergy U u v w := by
  unfold blockEnergy
  simp_rw [centeredTriple_scale,map_smul,scale_sq_norm, ← Finset.mul_sum]

theorem mixedOpen_positive_homogeneous (U : I → Submodule ℝ (PhysicalWeights G))
    (δ : ℝ) {p : RawTriple G} (hp : p ∈ mixedOpen U δ) (c : ℝ) (hc : 0<c) :
    c • p ∈ mixedOpen U δ := by
  rcases p with ⟨u,v,w⟩
  change 0 < totalEnergy (c • u) (c • v) (c • w) ∧ ∀ k,
    blockEnergy (U k) (c • u) (c • v) (c • w) <
      (1-δ) * totalEnergy (c • u) (c • v) (c • w)
  simp only [original_totalEnergy_scale,original_blockEnergy_scale]
  refine ⟨mul_pos (sq_pos_of_pos hc) hp.1,?_⟩
  intro k
  rw [mul_left_comm (1-δ)]
  exact mul_lt_mul_of_pos_left (hp.2 k) (sq_pos_of_pos hc)

theorem bandOpen_positive_homogeneous (U : Submodule ℝ (PhysicalWeights G))
    (δ₁ δ₂ : ℝ) {p : RawTriple G} (hp : p ∈ bandOpen U δ₁ δ₂) (c : ℝ) (hc : 0<c) :
    c • p ∈ bandOpen U δ₁ δ₂ := by
  rcases p with ⟨u,v,w⟩
  change 0 < totalEnergy (c • u) (c • v) (c • w) ∧
    (1-δ₂) * totalEnergy (c • u) (c • v) (c • w) <
      blockEnergy U (c • u) (c • v) (c • w) ∧
    blockEnergy U (c • u) (c • v) (c • w) <
      (1-δ₁) * totalEnergy (c • u) (c • v) (c • w)
  simp only [original_totalEnergy_scale,original_blockEnergy_scale]
  rw [mul_left_comm (1-δ₂),mul_left_comm (1-δ₁)]
  exact ⟨mul_pos (sq_pos_of_pos hc) hp.1, mul_lt_mul_of_pos_left hp.2.1 (sq_pos_of_pos hc),
    mul_lt_mul_of_pos_left hp.2.2 (sq_pos_of_pos hc)⟩

/-- A quantitative birth fraction plus conditional stability, stated
with the original product Gaussian and physical displacement. -/
def GaussianMotionCertificate (U : Set (RawTriple G)) (B : ℝ) : Prop :=
    ∃ (S : Set (RawTriple G)) (p : ℝ), IsOpen S ∧ S.Nonempty ∧ 0 < p ∧
      ∀ τ : ℝ, 0 < τ →
        (∀ x ∈ scaleTriple τ '' S, ∀ y : RawTriple G,
          ‖embedRawTriple y - embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ →
          y ∈ U) ∧
        ∀ m : ℕ, 0 < m →
          (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m)
            {x | coreHitCount (scaleTriple τ '' S) m x < (m:ℝ)*p/2} ≤
              ENNReal.ofReal (4 * (1-p) / ((m:ℝ)*p))

theorem orbit_family_gaussian_mixture_band [Finite I] (dim : I → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    {i j : I} (ne : i ≠ j) (ni : ∃ g, ρ i g ≠ ρ i 1) (nj : ∃ g, ρ j g ≠ ρ j 1)
    (δ₁ δ₂ : ℝ) (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) (B : ℝ) (hB : 0≤B) :
    let U := actualOrbitBlocks dim ρ
    GaussianMotionCertificate (mixedOpen U δ₂) B ∧
      GaussianMotionCertificate (bandOpen (U i) δ₁ δ₂) B := by
  let U := actualOrbitBlocks dim ρ
  obtain ⟨a,b,c,d⟩ := actual_nontrivial_orbits_mixed_and_band_open dim ρ simple distinct distinctConj ne
    ni nj δ₁ δ₂ h₁ h₁₂ h₂
  exact ⟨gaussian_motion_population (mixedOpen U δ₂) a b
    (fun hp z hz => mixedOpen_positive_homogeneous U δ₂ hp z hz) B hB,
    gaussian_motion_population (bandOpen (U i) δ₁ δ₂) c d
    (fun hp z hz => bandOpen_positive_homogeneous (U i) δ₁ δ₂ hp z hz) B hB⟩

#print axioms orbit_family_gaussian_mixture_band
end MAIS.O53
