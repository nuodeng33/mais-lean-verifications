import O53CentralCharacterDetection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace O53
open scoped BigOperators RealInnerProductSpace
variable {G : Type*} [Group G] [Fintype G]

theorem regularRestricted_mul (U : Submodule ℝ (G → ℝ)) (s : RegularStable U) (g h : G) :
    regularRestricted U s (g*h) = regularRestricted U s g * regularRestricted U s h := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext x
  change (v : G → ℝ) ((g*h)⁻¹*x) = (v : G → ℝ) (h⁻¹*(g⁻¹*x))
  simp [mul_assoc]

theorem regularRestricted_one (U : Submodule ℝ (G → ℝ)) (s : RegularStable U) :
    regularRestricted U s 1 = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext x
  change (v : G → ℝ) ((1 : G)⁻¹*x) = (v : G → ℝ) x
  simp

theorem regularCharacter_conj (U : Submodule ℝ (G → ℝ)) (s : RegularStable U) (g x : G) :
    regularCharacter U s (g*x*g⁻¹) = regularCharacter U s x := by
  unfold regularCharacter
  rw [regularRestricted_mul,regularRestricted_mul,LinearMap.trace_mul_comm,
    ← mul_assoc (regularRestricted U s g⁻¹) (regularRestricted U s g),
    ← regularRestricted_mul,inv_mul_cancel,regularRestricted_one,one_mul]

noncomputable def symmetricRegularCharacter
    (U : Submodule ℝ (G → ℝ)) (s : RegularStable U) (g : G) :=
  regularCharacter U s g + regularCharacter U s g⁻¹

theorem symmetricRegularCharacter_is_symmetric
    (U : Submodule ℝ (G → ℝ)) (s : RegularStable U) :
    SymmetricClassFunction (symmetricRegularCharacter U s) := by
  constructor
  · intro x y h
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    unfold symmetricRegularCharacter
    rw [regularCharacter_conj, show (g*x*g⁻¹)⁻¹ = g*x⁻¹*g⁻¹ by simp [mul_assoc],
      regularCharacter_conj]
  · intro g
    simp [symmetricRegularCharacter, add_comm]

def symmetricEuclidean : Submodule ℝ (EuclideanSpace ℝ G) where
  carrier := {v | SymmetricClassFunction ((EuclideanSpace.equiv G ℝ) v)}
  zero_mem' := by constructor <;> simp
  add_mem' hu hv := by
    constructor
    · intro x y h
      simp only [map_add, Pi.add_apply, hu.1 h, hv.1 h]
    · intro x
      simp only [map_add, Pi.add_apply, hu.2 x, hv.2 x]
  smul_mem' c u hu := by
    constructor
    · intro x y h
      simp only [map_smul, Pi.smul_apply, hu.1 h]
    · intro x
      simp only [map_smul, Pi.smul_apply, hu.2 x]

noncomputable def symmetricRealCharacterSet : Set (EuclideanSpace ℝ G) :=
  {v | ∃ (U : Submodule ℝ (G → ℝ)) (h : RegularIrreducible U),
    v = (EuclideanSpace.equiv G ℝ).symm (symmetricRegularCharacter U h.2.1)}

theorem symmetric_real_characters_span :
    Submodule.span ℝ (symmetricRealCharacterSet (G:=G)) = symmetricEuclidean (G:=G) := by
  classical
  let K := Submodule.span ℝ (symmetricRealCharacterSet (G:=G))
  have kle : K ≤ symmetricEuclidean := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,h,rfl⟩
    change SymmetricClassFunction ((EuclideanSpace.equiv G ℝ)
      ((EuclideanSpace.equiv G ℝ).symm (symmetricRegularCharacter U h.2.1)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact symmetricRegularCharacter_is_symmetric U h.2.1
  refine le_antisymm kle (fun v hv => ?_)
  let w := v - K.starProjection v
  have hsym : w ∈ symmetricEuclidean :=
    Submodule.sub_mem _ hv (kle (K.starProjection_apply_mem v))
  have ho : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have wz : w = 0 := by
    by_contra wn
    have fw : (EuclideanSpace.equiv G ℝ) w ≠ 0 := by
      intro hz
      apply wn ((EuclideanSpace.equiv G ℝ).injective (by simpa using hz))
    obtain ⟨U,h,hn⟩ := nonzero_symmetric_class_detected_by_irreducible_real_character hsym fw
    let χ := regularCharacter U h.2.1
    let f := (EuclideanSpace.equiv G ℝ) w
    have hassoc : (∑ g : G, f g * χ g⁻¹) = ∑ g : G, f g * χ g := by
      rw [← Equiv.sum_comp (Equiv.inv G) (fun g => f g * χ g⁻¹)]
      apply Finset.sum_congr rfl
      intro g _
      change f g⁻¹ * χ (g⁻¹)⁻¹ = f g * χ g
      have hi : f g⁻¹ = f g := (hsym : SymmetricClassFunction f).2 g
      rw [hi, inv_inv]
    let χv := (EuclideanSpace.equiv G ℝ).symm (symmetricRegularCharacter U h.2.1)
    have hχ : χv ∈ K := Submodule.subset_span ⟨U,h,rfl⟩
    have hz := K.inner_left_of_mem_orthogonal hχ ho
    have zero : (∑ g : G, f g * (χ g + χ g⁻¹)) = 0 := by
      simpa [PiLp.inner_apply, Real.inner_apply, χv, f, χ, symmetricRegularCharacter, mul_comm] using hz
    simp only [mul_add, Finset.sum_add_distrib, hassoc, ← two_mul] at zero
    exact hn ((mul_eq_zero.mp zero).resolve_left (two_ne_zero : (2 : ℝ) ≠ 0))
  exact (sub_eq_zero.mp wz).symm ▸ K.starProjection_apply_mem v

#print axioms symmetric_real_characters_span
end O53
