import O53RealCoefficientPairing

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]
variable {U V : Submodule ℝ (G → ℝ)}

def realRegularFunctional (u : U) : U →ₗ[ℝ] ℝ where
  toFun v := ∑ x : G, (u : G → ℝ) x * (v : G → ℝ) x
  map_add' v w := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by simp [Pi.smul_apply, mul_left_comm, Finset.mul_sum]

def ordinaryRealCoeff (hs : RegularStable U) (u v : U) (g : G) :=
  realRegularFunctional u (regularRestricted U hs g v)

theorem realCoeff_inverse_swap (hs : RegularStable U) (u v : U) (g : G) :
    ordinaryRealCoeff hs u v g⁻¹ = ordinaryRealCoeff hs v u g := by
  change (∑ x : G, (u : G → ℝ) x * (v : G → ℝ) ((g⁻¹)⁻¹*x)) =
    ∑ x : G, (v : G → ℝ) x * (u : G → ℝ) (g⁻¹*x)
  simp only [inv_inv]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun x => (v : G → ℝ) x * (u : G → ℝ) (g⁻¹*x))]
  apply Finset.sum_congr rfl
  intro x _
  change (u : G → ℝ) x * (v : G → ℝ) (g*x) =
    (v : G → ℝ) (g*x) * (u : G → ℝ) (g⁻¹*(g*x))
  simp [mul_comm]

theorem ordinary_real_coefficient_pairing_zero
    (hu : RegularIrreducible U) (hv : RegularIrreducible V)
    (notIso : ¬ ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap)
    (u₁ u₂ : U) (v₁ v₂ : V) :
    (∑ g : G, ordinaryRealCoeff hu.2.1 u₁ u₂ g * ordinaryRealCoeff hv.2.1 v₁ v₂ g) = 0 := by
  have z := inverse_matrix_coefficient_pairing_zero hu hv notIso
    (realRegularFunctional u₂) (realRegularFunctional v₁) u₁ v₂
  change (∑ g : G, ordinaryRealCoeff hu.2.1 u₂ u₁ g⁻¹ *
    ordinaryRealCoeff hv.2.1 v₁ v₂ g) = 0 at z
  simpa only [realCoeff_inverse_swap] using z

def realCoeffSpan (hs : RegularStable U) : Submodule ℝ (G → ℝ) :=
  Submodule.span ℝ {f | ∃ u v : U, f = ordinaryRealCoeff hs u v}

theorem ordinary_real_coefficient_spans_orthogonal
    (hu : RegularIrreducible U) (hv : RegularIrreducible V)
    (notIso : ¬ ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap)
    {f k : G → ℝ} (hf : f ∈ realCoeffSpan hu.2.1) (hk : k ∈ realCoeffSpan hv.2.1) :
    (∑ g : G, f g * k g) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u₁,u₂,rfl⟩ := hf
    induction hk using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨v₁,v₂,rfl⟩ := hk
      exact ordinary_real_coefficient_pairing_zero hu hv notIso u₁ u₂ v₁ v₂
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [Pi.add_apply,mul_add,Finset.sum_add_distrib,ih₁,ih₂]
    | smul c f _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,ih,mul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp [Pi.add_apply,add_mul,Finset.sum_add_distrib,ih₁,ih₂]
  | smul c f _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,ih,mul_zero]

#print axioms ordinary_real_coefficient_spans_orthogonal
end O53
