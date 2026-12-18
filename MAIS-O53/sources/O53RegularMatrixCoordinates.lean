import O53CenteredActualRealBlocks
import O53OrbitRealSpanEquality

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] {U : Submodule ℝ (G → ℝ)} {d : ℕ}

def regularRestrictedMonoid (hs : RegularStable U) : G →* (U →ₗ[ℝ] U) where
  toFun := regularRestricted U hs
  map_one' := regularRestricted_one U hs
  map_mul' := regularRestricted_mul U hs

noncomputable def regularMatrixRepresentation (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) : G →* Matrix (Fin d) (Fin d) ℝ :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (regularRestrictedMonoid hs)

theorem regularMatrixRepresentation_entry (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) (g : G) (i j : Fin d) :
    regularMatrixRepresentation hs b g i j = b.repr (regularRestricted U hs g (b j)) i := by
  exact LinearMap.toMatrix_apply b b _ i j

private theorem matrixCoeffExpand (hs : RegularStable U) (b : Module.Basis (Fin d) ℝ U)
    (l : U →ₗ[ℝ] ℝ) (v : U) (g : G) :
    l (regularRestricted U hs g v) =
      ∑ j : Fin d, b.repr v j *
        (∑ i : Fin d, l (b i) * regularMatrixRepresentation hs b g i j) := by
  classical
  have hExpand (w : U) : l w = ∑ i : Fin d, l (b i) * b.repr w i := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => by
    congr 1
    simpa only [regularMatrixRepresentation_entry] using hExpand (regularRestricted U hs g (b j)))

theorem every_regular_linear_coefficient_mem_original_matrix_span (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) (l : U →ₗ[ℝ] ℝ) (v : U) :
    (fun g => l (regularRestricted U hs g v)) ∈
      MAIS.O53.originalRealCoeffSpan (regularMatrixRepresentation hs b) := by
  let W := MAIS.O53.originalRealCoeffSpan (regularMatrixRepresentation hs b)
  have elem (i j : Fin d) : (fun g => regularMatrixRepresentation hs b g i j) ∈ W :=
    Submodule.subset_span ⟨(i,j),rfl⟩
  have hsum : (∑ j : Fin d, b.repr v j •
        (∑ i : Fin d, l (b i) • (fun g => regularMatrixRepresentation hs b g i j))) ∈ W :=
    W.sum_mem (fun j _ => W.smul_mem _ (W.sum_mem (fun i _ => W.smul_mem _ (elem i j))))
  have eq : (fun g => l (regularRestricted U hs g v)) =
      (∑ j : Fin d, b.repr v j •
        (∑ i : Fin d, l (b i) • (fun g => regularMatrixRepresentation hs b g i j))) := by
    funext g
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using matrixCoeffExpand hs b l v g
  rw [eq]
  exact hsum

theorem actual_regular_coeff_span_le_original_matrix_span (hs : RegularStable U)
    (b : Module.Basis (Fin d) ℝ U) :
    realCoeffSpan hs ≤ MAIS.O53.originalRealCoeffSpan (regularMatrixRepresentation hs b) := by
  apply Submodule.span_le.mpr
  rintro f ⟨u,v,rfl⟩
  exact every_regular_linear_coefficient_mem_original_matrix_span hs b (realRegularFunctional u) v

#print axioms actual_regular_coeff_span_le_original_matrix_span
end O53
