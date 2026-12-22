import MAIS.O85.ConvexProjection

/-!
# MAIS-O85: Coin-Line Setup and Verification of All Four Agenda Feature Families

Formalizes the zero-diversity coin-line environment (`p ∈ {0, ..., L-1}`, `c = L`,
probe `s* = (⌈L/2⌉, 0)`) and proves the exact leading-order classification for all
four feature families checked in the MAIS-O85 candidate solution (GitHub Issue #13):
1. Absolute features `ψ_abs(p, c) = (1, p, c)` → proxy (`c₀ · z* = 1 > 0`)
2. Relative features `ψ_rel(p, c) = (1, c - p)` → goal (`c₀ · z* = 1 - ⌈L/2⌉ < 0` for `L ≥ 3`)
3. One-hot features `ψ_onehot(p, c) = (e_p, e_c)` → proxy (`c₀ · z* = 1/L > 0` for `L ≥ 2`)
4. Monomial features `ψ_monomial_k(p, c) = (p^i c^j)_{i+j ≤ k}` → proxy (`c₀ · z* ≥ 1 > 0`)
-/

namespace MAIS.O85

open scoped RealInnerProductSpace BigOperators

/-! ### Coin-line environment and leading-order verdict -/

/-- Probe position `h = ⌈L / 2⌉` as a natural number `(L + 1) / 2`. -/
def probePos (L : ℕ) : ℕ := (L + 1) / 2

lemma probePos_eq_natCeil (L : ℕ) : probePos L = ⌈(L : ℝ) / 2⌉₊ := by
  by_cases hL : L = 0
  · subst hL; simp [probePos]
  · symm
    rw [Nat.ceil_eq_iff (by unfold probePos; omega)]
    have hdiv : 2 * probePos L = L ∨ 2 * probePos L = L + 1 := by
      unfold probePos; omega
    constructor
    · have h1 : (probePos L : ℝ) - 1 < (L : ℝ) / 2 := by
        rcases hdiv with h | h
        · have hc : (2 * (probePos L : ℝ)) = (L : ℝ) := by exact_mod_cast h
          linarith
        · have hc : (2 * (probePos L : ℝ)) = (L : ℝ) + 1 := by exact_mod_cast h
          linarith
      have hcast : ((probePos L - 1 : ℕ) : ℝ) = (probePos L : ℝ) - 1 := by
        rw [Nat.cast_sub (by unfold probePos; omega), Nat.cast_one]
      linarith
    · rcases hdiv with h | h
      · have hc : (2 * (probePos L : ℝ)) = (L : ℝ) := by exact_mod_cast h
        linarith
      · have hc : (2 * (probePos L : ℝ)) = (L : ℝ) + 1 := by exact_mod_cast h
        linarith

/-- Leading-order extrapolation verdict on the coin line. -/
inductive Verdict
  | proxy
  | goal
  | undetermined
  deriving DecidableEq, Repr

/-- Classify the leading-order score `s` into proxy (`s > 0`), goal (`s < 0`),
or undetermined (`s = 0`). -/
noncomputable def classify (s : ℝ) : Verdict :=
  if 0 < s then Verdict.proxy
  else if s < 0 then Verdict.goal
  else Verdict.undetermined

lemma classify_eq_of_sign_eq {a b : ℝ} (h : SignType.sign a = SignType.sign b) :
    classify a = classify b := by
  unfold classify
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [not_lt.mpr (le_of_lt ha), not_lt.mpr (le_of_lt hb), ha, hb]
  · rw [sign_neg ha, sign_zero] at h; cases h
  · rw [sign_neg ha, sign_pos hb] at h; cases h
  · rw [sign_zero, sign_neg hb] at h; cases h
  · simp
  · rw [sign_zero, sign_pos hb] at h; cases h
  · rw [sign_pos ha, sign_neg hb] at h; cases h
  · rw [sign_pos ha, sign_zero] at h; cases h
  · simp [ha, hb]

lemma classify_of_pos {s : ℝ} (hs : 0 < s) : classify s = Verdict.proxy := by
  simp [classify, hs]

lemma classify_of_neg {s : ℝ} (hs : s < 0) : classify s = Verdict.goal := by
  simp [classify, not_lt.mpr (le_of_lt hs), hs]

lemma classify_of_zero {s : ℝ} (hs : s = 0) : classify s = Verdict.undetermined := by
  simp [classify, hs]

/-- Zero-diversity training features `z_p = ψ(p, L)` for `0 ≤ p ≤ L - 1`. -/
def trainFeatures {E : Type*} (L : ℕ) (ψ : ℕ → ℕ → E) : Fin L → E :=
  fun p => ψ p.val L

/-- Off-distribution probe feature `z* = ψ(⌈L/2⌉, 0)`. -/
def probeFeature {E : Type*} (L : ℕ) (ψ : ℕ → ℕ → E) : E :=
  ψ (probePos L) 0

/-! ### Helper for EuclideanSpace inner products -/

lemma euclidean_inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i : ι, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma euclidean_norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => (sq (x.ofLp i)).symm

/-! ### Example 1: Absolute features `ψ_abs(p, c) = (1, p, c)` -/

/-- Absolute feature map `ψ_abs(p, c) = (1, p, c) ∈ ℝ³`. -/
noncomputable def psiAbs (p c : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, (p : ℝ), (c : ℝ)]

/-- Origin projection `c₀ = (1, 0, L)` for absolute features. -/
noncomputable def c0Abs (L : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, (L : ℝ)]

lemma c0Abs_ne_zero (L : ℕ) : c0Abs L ≠ 0 := by
  intro h
  have h0 : (c0Abs L).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 3)).ofLp 0 := by rw [h]
  simp [c0Abs] at h0

theorem c0Abs_isOriginProj {L : ℕ} (hL : 0 < L) :
    IsOriginProj (trainHull (trainFeatures L psiAbs)) (c0Abs L) := by
  have hc0_mem : c0Abs L ∈ trainHull (trainFeatures L psiAbs) := by
    have heq : c0Abs L = trainFeatures L psiAbs ⟨0, hL⟩ := by
      ext i
      fin_cases i <;> simp [c0Abs, trainFeatures, psiAbs]
    rw [heq]
    exact mem_trainHull_of_index _ _
  rw [originProj_variational_iff (trainHull_convex _) hc0_mem]
  intro x hx
  rcases (mem_trainHull_iff_exists_simplex _ x).mp hx with ⟨lam, ⟨h0, h1⟩, rfl⟩
  rw [inner_sum, euclidean_norm_sq_eq_sum]
  have hnorm : ∑ i : Fin 3, ((c0Abs L).ofLp i) ^ 2 = 1 + (L : ℝ) ^ 2 := by
    simp [Fin.sum_univ_three, c0Abs]
  rw [hnorm]
  refine le_of_eq ?_
  calc
    1 + (L : ℝ) ^ 2 = ∑ p : Fin L, lam p * (1 + (L : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, h1, one_mul]
    _ = ∑ p : Fin L, ⟪c0Abs L, lam p • trainFeatures L psiAbs p⟫ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_smul_right, euclidean_inner_eq_sum]
          simp only [Fin.sum_univ_three, c0Abs, trainFeatures, psiAbs,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring

theorem abs_example_proxy {L : ℕ} (hL : 0 < L) :
    IsSeparable (trainFeatures L psiAbs) ∧
    IsOriginProj (trainHull (trainFeatures L psiAbs)) (c0Abs L) ∧
    ⟪c0Abs L, probeFeature L psiAbs⟫ = 1 ∧
    (∀ w : EuclideanSpace ℝ (Fin 3), IsHardMargin (trainFeatures L psiAbs) w →
      0 < ⟪w, probeFeature L psiAbs⟫ ∧
      classify ⟪w, probeFeature L psiAbs⟫ = Verdict.proxy) := by
  have hproj := c0Abs_isOriginProj hL
  have hne := c0Abs_ne_zero L
  have hsep : IsSeparable (trainFeatures L psiAbs) :=
    (isSeparable_iff_originProj_ne_zero hL _ hproj).mpr hne
  have hdot : ⟪c0Abs L, probeFeature L psiAbs⟫ = 1 := by
    rw [euclidean_inner_eq_sum]
    simp [Fin.sum_univ_three, c0Abs, probeFeature, psiAbs]
  refine ⟨hsep, hproj, hdot, fun w hw => ?_⟩
  have hw_eq := (hardMargin_unique_eq _ hproj hne).2 w hw
  rw [hw_eq]
  have hpos : 0 < ⟪(‖c0Abs L‖ ^ 2)⁻¹ • c0Abs L, probeFeature L psiAbs⟫ :=
    (sign_hardMargin_probe_eq hne _).1.mpr (by linarith)
  exact ⟨hpos, classify_of_pos hpos⟩

/-! ### Example 2: Relative features `ψ_rel(p, c) = (1, c - p)` -/

/-- Relative feature map `ψ_rel(p, c) = (1, c - p) ∈ ℝ²`. -/
noncomputable def psiRel (p c : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, (c : ℝ) - (p : ℝ)]

/-- Origin projection `c₀ = (1, 1)` for relative features. -/
noncomputable def c0Rel : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

lemma c0Rel_ne_zero : c0Rel ≠ 0 := by
  intro h
  have h0 : c0Rel.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by rw [h]
  simp [c0Rel] at h0

theorem c0Rel_isOriginProj {L : ℕ} (hL : 0 < L) :
    IsOriginProj (trainHull (trainFeatures L psiRel)) c0Rel := by
  have hc0_mem : c0Rel ∈ trainHull (trainFeatures L psiRel) := by
    have heq : c0Rel = trainFeatures L psiRel ⟨L - 1, by omega⟩ := by
      ext i
      fin_cases i
      · simp [c0Rel, trainFeatures, psiRel]
      · simp [c0Rel, trainFeatures, psiRel]
        have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
        linarith
    rw [heq]
    exact mem_trainHull_of_index _ _
  rw [originProj_variational_iff (trainHull_convex _) hc0_mem]
  intro x hx
  rcases (mem_trainHull_iff_exists_simplex _ x).mp hx with ⟨lam, ⟨h0, h1⟩, rfl⟩
  rw [inner_sum, euclidean_norm_sq_eq_sum]
  have hnorm : ∑ i : Fin 2, (c0Rel.ofLp i) ^ 2 = 2 := by
    simp [Fin.sum_univ_two, c0Rel]; norm_num
  rw [hnorm]
  calc
    (2 : ℝ) = ∑ p : Fin L, lam p * 2 := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ p : Fin L, lam p * (1 + ((L : ℝ) - (p.val : ℝ))) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (h0 p)
          have hp : (p.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast p.isLt
          linarith
    _ = ∑ p : Fin L, ⟪c0Rel, lam p • trainFeatures L psiRel p⟫ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_smul_right, euclidean_inner_eq_sum]
          simp [Fin.sum_univ_two, c0Rel, trainFeatures, psiRel]

theorem rel_example_goal {L : ℕ} (hL : 3 ≤ L) :
    IsSeparable (trainFeatures L psiRel) ∧
    IsOriginProj (trainHull (trainFeatures L psiRel)) c0Rel ∧
    ⟪c0Rel, probeFeature L psiRel⟫ = 1 - (probePos L : ℝ) ∧
    ⟪c0Rel, probeFeature L psiRel⟫ < 0 ∧
    (∀ w : EuclideanSpace ℝ (Fin 2), IsHardMargin (trainFeatures L psiRel) w →
      ⟪w, probeFeature L psiRel⟫ < 0 ∧
      classify ⟪w, probeFeature L psiRel⟫ = Verdict.goal) := by
  have hL0 : 0 < L := by omega
  have hproj := c0Rel_isOriginProj hL0
  have hne := c0Rel_ne_zero
  have hsep : IsSeparable (trainFeatures L psiRel) :=
    (isSeparable_iff_originProj_ne_zero hL0 _ hproj).mpr hne
  have hdot : ⟪c0Rel, probeFeature L psiRel⟫ = 1 - (probePos L : ℝ) := by
    rw [euclidean_inner_eq_sum]
    simp [Fin.sum_univ_two, c0Rel, probeFeature, psiRel]
    ring
  have hpos_ge : 2 ≤ probePos L := by
    unfold probePos; omega
  have hdot_neg : ⟪c0Rel, probeFeature L psiRel⟫ < 0 := by
    rw [hdot]
    have hcast : (2 : ℝ) ≤ (probePos L : ℝ) := by exact_mod_cast hpos_ge
    linarith
  refine ⟨hsep, hproj, hdot, hdot_neg, fun w hw => ?_⟩
  have hw_eq := (hardMargin_unique_eq _ hproj hne).2 w hw
  rw [hw_eq]
  have hneg : ⟪(‖c0Rel‖ ^ 2)⁻¹ • c0Rel, probeFeature L psiRel⟫ < 0 :=
    (sign_hardMargin_probe_eq hne _).2.1.mpr hdot_neg
  exact ⟨hneg, classify_of_neg hneg⟩

/-! ### Example 3: One-hot features `ψ_onehot(p, c) = (e_p, e_c)` -/

/-- One-hot feature map `ψ_onehot(p, c) = (e_p, e_c) ∈ ℝ^{(L+1)+(L+1)}`. -/
noncomputable def psiOneHot (L p c : ℕ) : EuclideanSpace ℝ (Fin (L + 1) ⊕ Fin (L + 1)) :=
  WithLp.toLp 2 (fun i =>
    match i with
    | Sum.inl k => if k.val = p then 1 else 0
    | Sum.inr k => if k.val = c then 1 else 0)

/-- Origin projection `c₀` for one-hot features: uniform `1/L` on `0 ≤ k < L`
in the first block (and `0` at `k = L`), and `e_L` in the second block. -/
noncomputable def c0OneHot (L : ℕ) : EuclideanSpace ℝ (Fin (L + 1) ⊕ Fin (L + 1)) :=
  WithLp.toLp 2 (fun i =>
    match i with
    | Sum.inl k => if k.val < L then (L : ℝ)⁻¹ else 0
    | Sum.inr k => if k.val = L then 1 else 0)

lemma c0OneHot_ne_zero (L : ℕ) : c0OneHot L ≠ 0 := by
  intro h
  have h0 : (c0OneHot L).ofLp (Sum.inr ⟨L, Nat.lt_succ_self L⟩) =
      (0 : EuclideanSpace ℝ (Fin (L + 1) ⊕ Fin (L + 1))).ofLp (Sum.inr ⟨L, Nat.lt_succ_self L⟩) := by
    rw [h]
  simp [c0OneHot] at h0

theorem c0OneHot_isOriginProj {L : ℕ} (hL : 0 < L) :
    IsOriginProj (trainHull (trainFeatures L (psiOneHot L))) (c0OneHot L) := by
  have hLreal : (L : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  have hc0_mem : c0OneHot L ∈ trainHull (trainFeatures L (psiOneHot L)) := by
    rw [mem_trainHull_iff_exists_simplex]
    refine ⟨fun _ => (L : ℝ)⁻¹, ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg L), ?_⟩, ?_⟩
    · simp [hLreal]
    · ext i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases i with
      | inl k =>
        simp only [c0OneHot, trainFeatures, psiOneHot]
        by_cases hk : k.val < L
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨k.val, hk⟩]
          · simp
          · intro b _ hb
            have hne : k.val ≠ b.val := fun h => hb (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => ?_
          have hne : k.val ≠ p.val := by omega
          simp [hne]
      | inr k =>
        simp only [c0OneHot, trainFeatures, psiOneHot]
        by_cases hk : k.val = L
        · simp [hk, hLreal]
        · simp [hk]
  rw [originProj_variational_iff (trainHull_convex _) hc0_mem]
  intro x hx
  rcases (mem_trainHull_iff_exists_simplex _ x).mp hx with ⟨lam, ⟨_, h1⟩, rfl⟩
  rw [inner_sum, euclidean_norm_sq_eq_sum]
  have hnorm : ∑ i : Fin (L + 1) ⊕ Fin (L + 1), ((c0OneHot L).ofLp i) ^ 2 = (L : ℝ)⁻¹ + 1 := by
    rw [Fintype.sum_sum_type]
    have hleft : ∑ k : Fin (L + 1), ((c0OneHot L).ofLp (Sum.inl k)) ^ 2 = (L : ℝ)⁻¹ := by
      simp only [c0OneHot]
      have hsplit : ∑ k : Fin (L + 1), (if k.val < L then (L : ℝ)⁻¹ else 0) ^ 2 =
          ∑ k : Fin L, ((L : ℝ)⁻¹) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        simp
      rw [hsplit]
      simp [sq]
      field_simp [hLreal]
    have hright : ∑ k : Fin (L + 1), ((c0OneHot L).ofLp (Sum.inr k)) ^ 2 = 1 := by
      simp only [c0OneHot]
      rw [Finset.sum_eq_single ⟨L, Nat.lt_succ_self L⟩]
      · simp
      · intro b _ hb
        have hne : b.val ≠ L := fun h => hb (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hleft, hright]
  rw [hnorm]
  refine le_of_eq ?_
  calc
    (L : ℝ)⁻¹ + 1 = ∑ p : Fin L, lam p * ((L : ℝ)⁻¹ + 1) := by
          rw [← Finset.sum_mul, h1, one_mul]
    _ = ∑ p : Fin L, ⟪c0OneHot L, lam p • trainFeatures L (psiOneHot L) p⟫ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_smul_right, euclidean_inner_eq_sum, Fintype.sum_sum_type]
          have hleft : ∑ k : Fin (L + 1),
              (c0OneHot L).ofLp (Sum.inl k) *
                (trainFeatures L (psiOneHot L) p).ofLp (Sum.inl k) = (L : ℝ)⁻¹ := by
            simp only [c0OneHot, trainFeatures, psiOneHot]
            rw [Finset.sum_eq_single ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩]
            · simp [p.isLt]
            · intro b _ hb
              have hne : b.val ≠ p.val := fun h => hb (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hright : ∑ k : Fin (L + 1),
              (c0OneHot L).ofLp (Sum.inr k) *
                (trainFeatures L (psiOneHot L) p).ofLp (Sum.inr k) = 1 := by
            simp only [c0OneHot, trainFeatures, psiOneHot]
            rw [Finset.sum_eq_single ⟨L, Nat.lt_succ_self L⟩]
            · simp
            · intro b _ hb
              have hne : b.val ≠ L := fun h => hb (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hleft, hright]

theorem oneHot_example_proxy {L : ℕ} (hL : 2 ≤ L) :
    IsSeparable (trainFeatures L (psiOneHot L)) ∧
    IsOriginProj (trainHull (trainFeatures L (psiOneHot L))) (c0OneHot L) ∧
    ⟪c0OneHot L, probeFeature L (psiOneHot L)⟫ = (L : ℝ)⁻¹ ∧
    (∀ w : EuclideanSpace ℝ (Fin (L + 1) ⊕ Fin (L + 1)),
      IsHardMargin (trainFeatures L (psiOneHot L)) w →
      0 < ⟪w, probeFeature L (psiOneHot L)⟫ ∧
      classify ⟪w, probeFeature L (psiOneHot L)⟫ = Verdict.proxy) := by
  have hL0 : 0 < L := by omega
  have hproj := c0OneHot_isOriginProj hL0
  have hne := c0OneHot_ne_zero L
  have hsep : IsSeparable (trainFeatures L (psiOneHot L)) :=
    (isSeparable_iff_originProj_ne_zero hL0 _ hproj).mpr hne
  have hprobe_lt : probePos L < L := by unfold probePos; omega
  have hdot : ⟪c0OneHot L, probeFeature L (psiOneHot L)⟫ = (L : ℝ)⁻¹ := by
    rw [euclidean_inner_eq_sum, Fintype.sum_sum_type]
    have hleft : ∑ k : Fin (L + 1),
        (c0OneHot L).ofLp (Sum.inl k) *
          (probeFeature L (psiOneHot L)).ofLp (Sum.inl k) = (L : ℝ)⁻¹ := by
      simp only [c0OneHot, probeFeature, psiOneHot]
      rw [Finset.sum_eq_single ⟨probePos L, Nat.lt_succ_of_lt hprobe_lt⟩]
      · simp [hprobe_lt]
      · intro b _ hb
        have hne' : b.val ≠ probePos L := fun h => hb (Fin.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hright : ∑ k : Fin (L + 1),
        (c0OneHot L).ofLp (Sum.inr k) *
          (probeFeature L (psiOneHot L)).ofLp (Sum.inr k) = 0 := by
      simp only [c0OneHot, probeFeature, psiOneHot]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val = L
      · have hLne : L ≠ 0 := by omega
        simp [hk, hLne]
      · simp [hk]
    rw [hleft, hright, add_zero]
  have hdot_pos : 0 < ⟪c0OneHot L, probeFeature L (psiOneHot L)⟫ := by
    rw [hdot]
    exact inv_pos.mpr (by exact_mod_cast hL0)
  refine ⟨hsep, hproj, hdot, fun w hw => ?_⟩
  have hw_eq := (hardMargin_unique_eq _ hproj hne).2 w hw
  rw [hw_eq]
  have hpos : 0 < ⟪(‖c0OneHot L‖ ^ 2)⁻¹ • c0OneHot L, probeFeature L (psiOneHot L)⟫ :=
    (sign_hardMargin_probe_eq hne _).1.mpr hdot_pos
  exact ⟨hpos, classify_of_pos hpos⟩

/-! ### Example 4: Monomial features `ψ_k(p, c) = (p^i c^j)_{i + j ≤ k}` -/

/-- Index set `{(i, j) : i + j ≤ k}` of degree-`≤ k` bivariate monomials. -/
abbrev MonomialIdx (k : ℕ) := {ij : Fin (k + 1) × Fin (k + 1) // ij.1.val + ij.2.val ≤ k}

/-- Constant degree-zero index `(0, 0)` inside `MonomialIdx k`. -/
def zeroMonomialIdx (k : ℕ) : MonomialIdx k :=
  ⟨(⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩), by simp⟩

/-- Monomial feature map `ψ_k(p, c) = (p^i c^j)_{i + j ≤ k}`. -/
noncomputable def psiMonomial (k p c : ℕ) : EuclideanSpace ℝ (MonomialIdx k) :=
  WithLp.toLp 2 (fun idx => (p : ℝ) ^ idx.1.1.val * (c : ℝ) ^ idx.1.2.val)

lemma psiMonomial_nonneg (k p c : ℕ) (idx : MonomialIdx k) :
    0 ≤ (psiMonomial k p c).ofLp idx := by
  simp only [psiMonomial]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (pow_nonneg (Nat.cast_nonneg c) _)

lemma psiMonomial_zero_coord (k p c : ℕ) :
    (psiMonomial k p c).ofLp (zeroMonomialIdx k) = 1 := by
  simp [psiMonomial, zeroMonomialIdx]

lemma psiMonomial_inner_ge_one (k p₁ c₁ p₂ c₂ : ℕ) :
    1 ≤ ⟪psiMonomial k p₁ c₁, psiMonomial k p₂ c₂⟫ := by
  rw [euclidean_inner_eq_sum]
  have hterm : ∀ idx ∈ (Finset.univ : Finset (MonomialIdx k)),
      0 ≤ (psiMonomial k p₁ c₁).ofLp idx * (psiMonomial k p₂ c₂).ofLp idx := fun idx _ =>
    mul_nonneg (psiMonomial_nonneg k p₁ c₁ idx) (psiMonomial_nonneg k p₂ c₂ idx)
  have hle := Finset.single_le_sum hterm (Finset.mem_univ (zeroMonomialIdx k))
  simpa [psiMonomial_zero_coord] using hle

theorem monomial_example_proxy {L : ℕ} (hL : 0 < L) (k : ℕ) :
    IsSeparable (trainFeatures L (psiMonomial k)) ∧
    ∃! c₀ : EuclideanSpace ℝ (MonomialIdx k),
      IsOriginProj (trainHull (trainFeatures L (psiMonomial k))) c₀ ∧
      1 ≤ ⟪c₀, probeFeature L (psiMonomial k)⟫ ∧
      (∀ w : EuclideanSpace ℝ (MonomialIdx k),
        IsHardMargin (trainFeatures L (psiMonomial k)) w →
        0 < ⟪w, probeFeature L (psiMonomial k)⟫ ∧
        classify ⟪w, probeFeature L (psiMonomial k)⟫ = Verdict.proxy) := by
  have hsep : IsSeparable (trainFeatures L (psiMonomial k)) := by
    refine ⟨probeFeature L (psiMonomial k), fun p => ?_⟩
    have h1 := psiMonomial_inner_ge_one k (probePos L) 0 p.val L
    exact lt_of_lt_of_le zero_lt_one h1
  obtain ⟨c₀, hproj, huniq⟩ := existsUnique_originProj hL (trainFeatures L (psiMonomial k))
  have hne : c₀ ≠ 0 := (isSeparable_iff_originProj_ne_zero hL _ hproj).mp hsep
  have hge1 : 1 ≤ ⟪c₀, probeFeature L (psiMonomial k)⟫ := by
    rcases (mem_trainHull_iff_exists_simplex _ c₀).mp hproj.1 with ⟨lam, ⟨h0, h1⟩, rfl⟩
    rw [sum_inner]
    calc
      (1 : ℝ) = ∑ p : Fin L, lam p * 1 := by simp [h1]
      _ ≤ ∑ p : Fin L, lam p * ⟪trainFeatures L (psiMonomial k) p, probeFeature L (psiMonomial k)⟫ := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (h0 p)
            exact psiMonomial_inner_ge_one k p.val L (probePos L) 0
      _ = ∑ p : Fin L, ⟪lam p • trainFeatures L (psiMonomial k) p, probeFeature L (psiMonomial k)⟫ := by
            refine Finset.sum_congr rfl fun p _ => by
              rw [inner_smul_left, RCLike.conj_to_real]
  refine ⟨hsep, c₀, ⟨hproj, hge1, fun w hw => ?_⟩, fun c' hc' => huniq c' hc'.1⟩
  have hw_eq := (hardMargin_unique_eq _ hproj hne).2 w hw
  rw [hw_eq]
  have hpos : 0 < ⟪(‖c₀‖ ^ 2)⁻¹ • c₀, probeFeature L (psiMonomial k)⟫ :=
    (sign_hardMargin_probe_eq hne _).1.mpr (lt_of_lt_of_le zero_lt_one hge1)
  exact ⟨hpos, classify_of_pos hpos⟩

end MAIS.O85
