import O53OrbitRealSpanEquality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace MAIS.O53
open scoped BigOperators
open Matrix
noncomputable section

variable {G : Type*} [Group G] [Fintype G] {d k : ℕ}

abbrev PhysicalWeights (G : Type*) := EuclideanSpace ℝ G

def asPhysical (U : Submodule ℝ (G → ℝ)) : Submodule ℝ (PhysicalWeights G) :=
  U.map ((WithLp.linearEquiv 2 ℝ (G → ℝ)).symm.toLinearMap)

def centerWeight (w : G → ℝ) : PhysicalWeights G :=
  WithLp.toLp 2 (fun a => w a - (∑ b, w b) / (Fintype.card G : ℝ))

def centeredTriple (u v w : G → ℝ) : Fin 3 → PhysicalWeights G :=
  ![centerWeight u, centerWeight v, centerWeight w]

def blockEnergy (U : Submodule ℝ (PhysicalWeights G)) (u v w : G → ℝ) : ℝ :=
  ∑ j, ‖U.starProjection (centeredTriple u v w j)‖ ^ 2

def totalEnergy (u v w : G → ℝ) : ℝ :=
  ∑ j, ‖centeredTriple u v w j‖ ^ 2

def paperPure (U : Submodule ℝ (PhysicalWeights G)) (δ : ℝ) (u v w : G → ℝ) : Prop :=
  0 < totalEnergy u v w ∧ 1 - δ ≤ blockEnergy U u v w / totalEnergy u v w

theorem centered_purity_iff_common_scaled_energy
    (U : Submodule ℝ (PhysicalWeights G)) (δ c : ℝ) (hc : 0 < c) (u v w : G → ℝ) :
    paperPure U δ u v w ↔
      0 < c * totalEnergy u v w ∧ (1 - δ) * (c * totalEnergy u v w) ≤ c * blockEnergy U u v w := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨mul_pos hc h,?_⟩
    calc
      (1 - δ) * (c * totalEnergy u v w) = c * ((1 - δ) * totalEnergy u v w) := by ring
      _ ≤ c * blockEnergy U u v w := mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mp p) hc.le
  · rintro ⟨h,p⟩
    have ht : 0 < totalEnergy u v w := pos_of_mul_pos_right h hc.le
    refine ⟨ht,(le_div_iff₀ ht).mpr ?_⟩
    refine le_of_mul_le_mul_left ?_ hc
    calc
      c * ((1 - δ) * totalEnergy u v w) = (1 - δ) * (c * totalEnergy u v w) := by ring
      _ ≤ c * blockEnergy U u v w := p

theorem original_centered_projection_energy_and_purity_unchanged
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0)
    (σ : Representation ℂ G (Fin k → ℂ)) (e : W ≃ₗ[ℂ] (Fin k → ℂ))
    (he : ∀ g (v : W), e ⟨originalComplexMatrixRep ρ g v,hs g v v.property⟩ = σ g (e v))
    (δ : ℝ) (u v w : G → ℝ) :
    let U := asPhysical (originalRealCoeffSpan ρ)
    let V := asPhysical (orbitRealCoeffSpan σ)
    (∀ j, U.starProjection (centeredTriple u v w j) =
        V.starProjection (centeredTriple u v w j)) ∧
      blockEnergy U u v w = blockEnergy V u v w ∧
      (paperPure U δ u v w ↔ paperPure V δ u v w) := by
  have H : asPhysical (originalRealCoeffSpan ρ) = asPhysical (orbitRealCoeffSpan σ) :=
    congrArg asPhysical (original_real_coeff_space_is_exact_complex_orbit_real_span ρ W hs x hx hn σ e he)
  dsimp only
  rw [H]
  exact ⟨fun _ => rfl,rfl,Iff.rfl⟩

theorem constants_are_dead_in_original_energy
    (U : Submodule ℝ (PhysicalWeights G)) (δ a b c : ℝ) :
    ¬ paperPure U δ (fun _ => a) (fun _ => b) (fun _ => c) := by
  classical
  have ht : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have h (x : ℝ) : centerWeight (G := G) (fun _ => x) = 0 := by
    ext i
    change x - (∑ _ : G, x) / (Fintype.card G : ℝ) = 0
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ ht, sub_self]
  have raw : centeredTriple (G := G) (fun _ => a) (fun _ => b) (fun _ => c) = 0 := by
    funext j
    fin_cases j <;> simp [centeredTriple,h]
  simp [paperPure,totalEnergy,raw]

omit [Group G] in
theorem counting_energy_is_actual_coordinate_sum
    (U : Submodule ℝ (PhysicalWeights G)) (u v w : G → ℝ) :
    blockEnergy U u v w =
      ∑ j, ∑ g, ((U.starProjection (centeredTriple u v w j)) g)^2 := by
  unfold blockEnergy
  exact Finset.sum_congr rfl (fun j _ => EuclideanSpace.real_norm_sq_eq _)

theorem centered_weight_zero_iff_constant (u : G → ℝ) :
    centerWeight u = 0 ↔ ∃ c : ℝ, ∀ x, u x = c := by
  constructor
  · intro H
    refine ⟨(∑ i, u i) / (Fintype.card G : ℝ),?_⟩
    intro i
    have h := congrArg (fun p : PhysicalWeights G => p i) H
    change u i - (∑ j, u j) / (Fintype.card G : ℝ) = 0 at h
    exact sub_eq_zero.mp h
  · rintro ⟨c,h⟩
    have ht : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
    ext i
    change u i - (∑ j, u j) / (Fintype.card G : ℝ) = 0
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ ht,sub_self]

#print axioms counting_energy_is_actual_coordinate_sum
#print axioms centered_weight_zero_iff_constant
#print axioms original_centered_projection_energy_and_purity_unchanged
#print axioms centered_purity_iff_common_scaled_energy
#print axioms constants_are_dead_in_original_energy
end
end MAIS.O53
