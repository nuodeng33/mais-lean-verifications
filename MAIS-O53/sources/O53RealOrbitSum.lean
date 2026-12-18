import O53RealOrbitDescent
namespace MAIS.O53
noncomputable section
open Matrix
variable {G : Type*} [Group G] {d : ℕ}

def orbitConj (x : Fin d → ℂ) : Fin d → ℂ := fun i => star (x i)

@[simp] theorem orbitConj_invol (x : Fin d → ℂ) : orbitConj (orbitConj x) = x := by
  ext i
  simp [orbitConj]

def orbitConjSubmodule (W : Submodule ℂ (Fin d → ℂ)) : Submodule ℂ (Fin d → ℂ) where
  carrier := {x | orbitConj x ∈ W}
  zero_mem' := by
    change orbitConj 0 ∈ W
    have hz : orbitConj (0 : Fin d → ℂ) = 0 := by ext i; simp [orbitConj]
    rw [hz]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change orbitConj x ∈ W at hx
    change orbitConj y ∈ W at hy
    change orbitConj (x+y) ∈ W
    convert W.add_mem hx hy using 1
    ext i
    simp [orbitConj]
  smul_mem' := by
    intro a x hx
    change orbitConj x ∈ W at hx
    change orbitConj (a • x) ∈ W
    convert W.smul_mem (star a) hx using 1
    ext i
    simp [orbitConj]

theorem original_orbit_sum_top
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (W : Submodule ℂ (Fin d → ℂ))
    (hs : ∀ g, ∀ x ∈ W, originalComplexMatrixRep ρ g x ∈ W)
    (x : Fin d → ℂ) (hx : x ∈ W) (hn : x ≠ 0) :
    W ⊔ orbitConjSubmodule W = ⊤ := by
  have hcomm (g : G) (z : Fin d → ℂ) :
      orbitConj (originalComplexMatrixRep ρ g z) =
        originalComplexMatrixRep ρ g (orbitConj z) := by
    change orbitConj (((RingHom.mapMatrix Complex.ofRealHom) (ρ g)).toLinAlgEquiv' z) = _
    simp only [Matrix.toLinAlgEquiv'_apply]
    ext i
    simp [orbitConj, originalComplexMatrixRep, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec,
      dotProduct, RingHom.mapMatrix_apply, mul_comm]
  have hC (z : Fin d → ℂ) (hz : z ∈ W ⊔ orbitConjSubmodule W) :
      orbitConj z ∈ W ⊔ orbitConjSubmodule W := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    apply Submodule.mem_sup.mpr
    refine ⟨orbitConj v, hv, orbitConj u, ?_, ?_⟩
    · change orbitConj (orbitConj u) ∈ W
      simpa using hu
    · ext i
      simp [orbitConj, add_comm]
  have hM (g : G) (z : Fin d → ℂ) (hz : z ∈ W ⊔ orbitConjSubmodule W) :
      originalComplexMatrixRep ρ g z ∈ W ⊔ orbitConjSubmodule W := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    apply Submodule.mem_sup.mpr
    refine ⟨_, hs g u hu, originalComplexMatrixRep ρ g v, ?_, by rw [map_add]⟩
    change orbitConj (originalComplexMatrixRep ρ g v) ∈ W
    rw [hcomm]
    exact hs g _ hv
  apply original_real_descent_forces_top ρ _ hC _ x ((show W ≤ W ⊔ orbitConjSubmodule W from le_sup_left) hx) hn
  intro g v hv
  convert hM g _ hv using 1
  ext i
  change ((ρ g *ᵥ v) i : ℂ) = _
  push_cast
  simp [originalComplexMatrixRep, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
    RingHom.mapMatrix_apply]
  change Complex.ofRealHom (∑ j, ρ g i j * v j) =
    ∑ j, Complex.ofRealHom (ρ g i j) * Complex.ofRealHom (v j)
  simp only [map_sum, map_mul]
end
end MAIS.O53
#print axioms MAIS.O53.original_orbit_sum_top
