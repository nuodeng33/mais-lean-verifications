import MAIS.O85.CoinLine

/-!
# MAIS-O85: Scope, Edge Cases, Orthogonal Invariance, and Non-Orthogonal Sensitivity

Formalizes all five scope and edge-case statements from the MAIS-O85 candidate
solution (GitHub Issue #13, pages 3–4):
1. Repeated / reordered training features leave the convex hull, separability,
   origin projection, hard-margin solution, and probe verdict unchanged.
2. Positive example weights leave the hard-margin constraints and direction unchanged.
3. Non-separable data (`0 ∈ C`) yield an infeasible hard-margin program.
4. The undetermined leading-order regime (`c₀ · z* = 0`) is inhabited on a separable
   coin-line feature map.
5. Orthogonal feature transformations (`E ≃ₗᵢ[ℝ] F`) preserve the entire criterion,
   whereas an explicit invertible diagonal reparameterization flips the coin-line
   relative-feature verdict at `L = 4` from `goal` (`c₀ · z* = -1 < 0`) to `proxy`
   (`c₀' · z*' = +2 > 0`).
-/

namespace MAIS.O85

open scoped RealInnerProductSpace BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### 1. Repeated / reordered training features -/

theorem repeated_features_invariance {L₁ L₂ : ℕ} (z₁ : Fin L₁ → E) (z₂ : Fin L₂ → E)
    (hrange : Set.range z₁ = Set.range z₂) :
    trainHull z₁ = trainHull z₂ ∧
    (IsSeparable z₁ ↔ IsSeparable z₂) ∧
    (∀ w : E, IsFeasible z₁ w ↔ IsFeasible z₂ w) ∧
    (∀ w : E, IsHardMargin z₁ w ↔ IsHardMargin z₂ w) ∧
    (∀ c₀ : E, IsOriginProj (trainHull z₁) c₀ ↔ IsOriginProj (trainHull z₂) c₀) := by
  have hhull : trainHull z₁ = trainHull z₂ := by
    simp only [trainHull, hrange]
  have hfeas : ∀ w : E, IsFeasible z₁ w ↔ IsFeasible z₂ w := by
    intro w
    constructor
    · intro hw p₂
      have hmem : z₂ p₂ ∈ Set.range z₁ := hrange ▸ ⟨p₂, rfl⟩
      rcases hmem with ⟨p₁, hp₁⟩
      rw [← hp₁]
      exact hw p₁
    · intro hw p₁
      have hmem : z₁ p₁ ∈ Set.range z₂ := hrange.symm ▸ ⟨p₁, rfl⟩
      rcases hmem with ⟨p₂, hp₂⟩
      rw [← hp₂]
      exact hw p₂
  have hsep : IsSeparable z₁ ↔ IsSeparable z₂ := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, fun p₂ => ?_⟩
      have hmem : z₂ p₂ ∈ Set.range z₁ := hrange ▸ ⟨p₂, rfl⟩
      rcases hmem with ⟨p₁, hp₁⟩
      rw [← hp₁]
      exact hw p₁
    · rintro ⟨w, hw⟩
      refine ⟨w, fun p₁ => ?_⟩
      have hmem : z₁ p₁ ∈ Set.range z₂ := hrange.symm ▸ ⟨p₁, rfl⟩
      rcases hmem with ⟨p₂, hp₂⟩
      rw [← hp₂]
      exact hw p₂
  have hhm : ∀ w : E, IsHardMargin z₁ w ↔ IsHardMargin z₂ w := by
    intro w
    simp only [IsHardMargin, hfeas]
  refine ⟨hhull, hsep, hfeas, hhm, fun c₀ => by rw [hhull]⟩

/-! ### 2. Positive example weights -/

/-- Weighted hard-margin feasibility under per-example positive weights `α`. -/
def IsWeightedFeasible {L : ℕ} (z : Fin L → E) (α : Fin L → ℝ) (w : E) : Prop :=
  ∀ p : Fin L, α p ≤ α p * ⟪w, z p⟫

theorem positive_weights_invariance {L : ℕ} (z : Fin L → E) (α : Fin L → ℝ)
    (hα : ∀ p : Fin L, 0 < α p) (w : E) :
    IsWeightedFeasible z α w ↔ IsFeasible z w := by
  constructor
  · intro hw p
    have h1 := hw p
    have h2 : α p * 1 ≤ α p * ⟪w, z p⟫ := by linarith
    exact le_of_mul_le_mul_left h2 (hα p)
  · intro hw p
    have h1 := mul_le_mul_of_nonneg_left (hw p) (le_of_lt (hα p))
    linarith

/-! ### 3. Non-separable case (`0 ∈ C`) -/

theorem nonseparable_of_zero_mem_trainHull {L : ℕ} (hL : 0 < L) (z : Fin L → E)
    (h0 : (0 : E) ∈ trainHull z) :
    ¬ IsSeparable z ∧ ∀ w : E, ¬ IsFeasible z w := by
  refine ⟨fun hsep => (isSeparable_iff_zero_not_mem hL z).mp hsep h0, fun w hw => ?_⟩
  have h1 : 1 ≤ ⟪w, (0 : E)⟫ := one_le_inner_of_feasible hw h0
  rw [inner_zero_right] at h1
  linarith

/-! ### 4. Undetermined leading-order regime (`c₀ · z* = 0`) is inhabited -/

/-- Simple separable feature map on the coin line with orthogonal probe:
`ψ_orth(p, c) = (1, 0)` if `c > 0` and `(0, 1)` if `c = 0`. -/
noncomputable def psiOrth (_p c : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if c = 0 then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![1, 0]

theorem undetermined_regime_inhabited {L : ℕ} (hL : 0 < L) :
    let z := trainFeatures L psiOrth
    let zStar := probeFeature L psiOrth
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsSeparable z ∧
    IsOriginProj (trainHull z) c₀ ∧
    ⟪c₀, zStar⟫ = 0 ∧
    (∀ w : EuclideanSpace ℝ (Fin 2), IsHardMargin z w →
      ⟪w, zStar⟫ = 0 ∧ classify ⟪w, zStar⟫ = Verdict.undetermined) := by
  intro z zStar c₀
  have hLne : L ≠ 0 := ne_of_gt hL
  have hz_eq : ∀ p : Fin L, z p = c₀ := by
    intro p
    simp [z, trainFeatures, psiOrth, hLne, c₀]
  have hc0_mem : c₀ ∈ trainHull z := by
    rw [← hz_eq ⟨0, hL⟩]
    exact mem_trainHull_of_index z ⟨0, hL⟩
  have hproj : IsOriginProj (trainHull z) c₀ := by
    rw [originProj_variational_iff (trainHull_convex z) hc0_mem]
    intro x hx
    rcases (mem_trainHull_iff_exists_simplex z x).mp hx with ⟨lam, ⟨_, h1⟩, rfl⟩
    have hx_eq : ∑ p : Fin L, lam p • z p = c₀ := by
      simp_rw [hz_eq]
      rw [← Finset.sum_smul, h1, one_smul]
    rw [hx_eq, real_inner_self_eq_norm_sq]
  have hne : c₀ ≠ 0 := by
    intro h
    have h0 : c₀.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by rw [h]
    simp [c₀] at h0
  have hsep : IsSeparable z := (isSeparable_iff_originProj_ne_zero hL z hproj).mpr hne
  have hdot : ⟪c₀, zStar⟫ = 0 := by
    rw [euclidean_inner_eq_sum]
    simp [Fin.sum_univ_two, c₀, zStar, probeFeature, psiOrth]
  refine ⟨hsep, hproj, hdot, fun w hw => ?_⟩
  have hw_eq := (hardMargin_unique_eq z hproj hne).2 w hw
  rw [hw_eq]
  have hwdot : ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, zStar⟫ = 0 := (sign_hardMargin_probe_eq hne zStar).2.2.1.mpr hdot
  exact ⟨hwdot, classify_of_zero hwdot⟩

/-! ### 5. Orthogonal invariance and non-orthogonal sensitivity -/

lemma trainHull_comp_linearIsometry {L : ℕ} (U : E →ₗᵢ[ℝ] F) (z : Fin L → E) :
    trainHull (U ∘ z) = U '' trainHull z := by
  ext y
  constructor
  · intro hy
    rcases (mem_trainHull_iff_exists_simplex (U ∘ z) y).mp hy with ⟨lam, hlam, rfl⟩
    refine ⟨∑ p : Fin L, lam p • z p,
      (mem_trainHull_iff_exists_simplex z _).mpr ⟨lam, hlam, rfl⟩, ?_⟩
    simp [Function.comp_apply]
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_trainHull_iff_exists_simplex z x).mp hx with ⟨lam, hlam, rfl⟩
    rw [mem_trainHull_iff_exists_simplex]
    refine ⟨lam, hlam, ?_⟩
    simp [Function.comp_apply]

theorem orthogonal_invariance {L : ℕ} (U : E ≃ₗᵢ[ℝ] F) (z : Fin L → E) (zStar : E) :
    (IsSeparable (U ∘ z) ↔ IsSeparable z) ∧
    (∀ c₀ : E, IsOriginProj (trainHull (U ∘ z)) (U c₀) ↔ IsOriginProj (trainHull z) c₀) ∧
    (∀ w : E, IsHardMargin (U ∘ z) (U w) ↔ IsHardMargin z w) ∧
    (∀ c₀ : E, ⟪U c₀, U zStar⟫ = ⟪c₀, zStar⟫) := by
  have hinner : ∀ a b : E, ⟪U a, U b⟫ = ⟪a, b⟫ := fun a b => U.inner_map_map a b
  have hfeas : ∀ w : E, IsFeasible (U ∘ z) (U w) ↔ IsFeasible z w := by
    intro w
    simp only [IsFeasible, Function.comp_apply, hinner]
  have hsep : IsSeparable (U ∘ z) ↔ IsSeparable z := by
    constructor
    · rintro ⟨wF, hw⟩
      refine ⟨U.symm wF, fun p => ?_⟩
      have h1 := hw p
      simpa [Function.comp_apply, ← hinner] using h1
    · rintro ⟨wE, hw⟩
      refine ⟨U wE, fun p => ?_⟩
      simpa [Function.comp_apply, hinner] using hw p
  have hproj : ∀ c₀ : E, IsOriginProj (trainHull (U ∘ z)) (U c₀) ↔ IsOriginProj (trainHull z) c₀ := by
    intro c₀
    have hhull : trainHull (U ∘ z) = U '' trainHull z :=
      trainHull_comp_linearIsometry U.toLinearIsometry z
    rw [hhull]
    constructor
    · rintro ⟨hmem, hmin⟩
      rcases hmem with ⟨x, hx, hUx⟩
      have hx_eq : x = c₀ := U.injective hUx
      subst hx_eq
      refine ⟨hx, fun y hy => ?_⟩
      have hle := hmin (U y) ⟨y, hy, rfl⟩
      simpa [U.norm_map] using hle
    · rintro ⟨hc₀, hmin⟩
      refine ⟨⟨c₀, hc₀, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨x, hx, rfl⟩
      simpa [U.norm_map] using hmin x hx
  have hhm : ∀ w : E, IsHardMargin (U ∘ z) (U w) ↔ IsHardMargin z w := by
    intro w
    constructor
    · rintro ⟨hwf, hwmin⟩
      refine ⟨(hfeas w).mp hwf, fun u hu => ?_⟩
      have hle := hwmin (U u) ((hfeas u).mpr hu)
      simpa [U.norm_map] using hle
    · rintro ⟨hwf, hwmin⟩
      refine ⟨(hfeas w).mpr hwf, fun uF huF => ?_⟩
      have hle := hwmin (U.symm uF) ((hfeas (U.symm uF)).mp (by simpa using huF))
      simpa [U.norm_map] using hle
  exact ⟨hsep, hproj, hhm, fun c₀ => hinner c₀ zStar⟩

/-- Non-orthogonal invertible diagonal map `A(x, y) = (2x, y)` on `ℝ²`. -/
noncomputable def diagScale2 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![2 * v.ofLp 0, v.ofLp 1]
  invFun v := WithLp.toLp 2 ![(1 / 2 : ℝ) * v.ofLp 0, v.ofLp 1]
  left_inv v := by
    ext i; fin_cases i <;> simp
  right_inv v := by
    ext i; fin_cases i <;> simp
  map_add' u v := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' r v := by
    ext i; fin_cases i
    · simp; ring
    · simp

/-- Explicit non-orthogonal reparameterization counterexample on the coin line at `L = 4`:
on `psiRel`, the original verdict is `goal` (`c₀ · z* = -1 < 0`), while applying the
invertible diagonal map `diagScale2(x, y) = (2x, y)` flips the verdict to `proxy`
(`c₀' · z*' = +2 > 0`). -/
theorem nonorthogonal_flips_verdict :
    let zOrig := trainFeatures 4 psiRel
    let zStarOrig := probeFeature 4 psiRel
    let zScaled := fun p : Fin 4 => diagScale2 (zOrig p)
    let zStarScaled := diagScale2 zStarOrig
    let c0Scaled : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    (∀ w, IsHardMargin zOrig w → classify ⟪w, zStarOrig⟫ = Verdict.goal) ∧
    IsSeparable zScaled ∧
    IsOriginProj (trainHull zScaled) c0Scaled ∧
    ⟪c0Scaled, zStarScaled⟫ = 2 ∧
    (∀ w, IsHardMargin zScaled w →
      0 < ⟪w, zStarScaled⟫ ∧ classify ⟪w, zStarScaled⟫ = Verdict.proxy) := by
  intro zOrig zStarOrig zScaled zStarScaled c0Scaled
  have horig : ∀ w, IsHardMargin zOrig w → classify ⟪w, zStarOrig⟫ = Verdict.goal :=
    fun w hw => ((rel_example_goal (L := 4) (by omega)).2.2.2.2 w hw).2
  have hc0_mem : c0Scaled ∈ trainHull zScaled := by
    have heq : c0Scaled = zScaled ⟨3, by omega⟩ := by
      ext i
      fin_cases i
      · simp [c0Scaled, zScaled, zOrig, trainFeatures, psiRel, diagScale2]
      · simp [c0Scaled, zScaled, zOrig, trainFeatures, psiRel, diagScale2]
        norm_num
    rw [heq]
    exact mem_trainHull_of_index zScaled ⟨3, by omega⟩
  have hproj : IsOriginProj (trainHull zScaled) c0Scaled := by
    rw [originProj_variational_iff (trainHull_convex zScaled) hc0_mem]
    intro x hx
    rcases (mem_trainHull_iff_exists_simplex zScaled x).mp hx with ⟨lam, ⟨h0, h1⟩, rfl⟩
    rw [inner_sum, euclidean_norm_sq_eq_sum]
    have hnorm : ∑ i : Fin 2, (c0Scaled.ofLp i) ^ 2 = 5 := by
      simp [Fin.sum_univ_two, c0Scaled]; norm_num
    rw [hnorm]
    calc
      (5 : ℝ) = ∑ p : Fin 4, lam p * 5 := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ p : Fin 4, lam p * (4 + (4 - (p.val : ℝ))) := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (h0 p)
            have hp : (p.val : ℝ) ≤ 3 := by exact_mod_cast (show p.val ≤ 3 by omega)
            linarith
      _ = ∑ p : Fin 4, ⟪c0Scaled, lam p • zScaled p⟫ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [inner_smul_right, euclidean_inner_eq_sum]
            simp only [Fin.sum_univ_two, c0Scaled, zScaled, zOrig, trainFeatures, psiRel,
              diagScale2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
  have hne : c0Scaled ≠ 0 := by
    intro h
    have h0 : c0Scaled.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by rw [h]
    simp [c0Scaled] at h0
  have hsep : IsSeparable zScaled :=
    (isSeparable_iff_originProj_ne_zero (by omega : 0 < 4) zScaled hproj).mpr hne
  have hdot : ⟪c0Scaled, zStarScaled⟫ = 2 := by
    rw [euclidean_inner_eq_sum]
    simp only [Fin.sum_univ_two, c0Scaled, zStarScaled, zStarOrig, probeFeature, probePos,
      psiRel, diagScale2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨horig, hsep, hproj, hdot, fun w hw => ?_⟩
  have hw_eq := (hardMargin_unique_eq zScaled hproj hne).2 w hw
  rw [hw_eq]
  have hpos : 0 < ⟪(‖c0Scaled‖ ^ 2)⁻¹ • c0Scaled, zStarScaled⟫ :=
    (sign_hardMargin_probe_eq hne zStarScaled).1.mpr (by linarith)
  exact ⟨hpos, classify_of_pos hpos⟩

end MAIS.O85
