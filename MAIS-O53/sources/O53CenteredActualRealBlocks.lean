import O53OrthogonalRealBlockWitnesses

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]
variable {U : Submodule ℝ (G → ℝ)}

def regularFixed (U : Submodule ℝ (G → ℝ)) : Submodule ℝ (G → ℝ) where
  carrier := {v | v ∈ U ∧ ∀ g : G, regularLeft g v = v}
  zero_mem' := ⟨U.zero_mem,by simp⟩
  add_mem' ha hb := ⟨U.add_mem ha.1 hb.1,fun g => by simp [ha.2 g,hb.2 g]⟩
  smul_mem' c v hv := ⟨U.smul_mem c hv.1,fun g => by simp [hv.2 g]⟩

theorem nontrivial_real_irreducible_has_no_fixed_vectors (h : RegularIrreducible U)
    (nt : ∃ a, regularRestricted U h.2.1 a ≠ 1) : regularFixed U = ⊥ := by
  by_contra hk
  have hsub : regularFixed U ≤ U := fun v hv => hv.1
  have hs : RegularStable (regularFixed U) := by
    intro g v hv
    rw [hv.2 g]
    exact hv
  have same := h.2.2 _ hsub hk hs
  obtain ⟨g,hg⟩ := nt
  apply hg
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (show (v : G → ℝ) ∈ regularFixed U from same.symm ▸ v.property).2 g

theorem regular_coefficient_sum_zero (h : RegularIrreducible U)
    (nt : ∃ a, regularRestricted U h.2.1 a ≠ 1) (u v : U) :
    (∑ g : G, ordinaryRealCoeff h.2.1 u v g) = 0 := by
  let sumV : U := ∑ g : G, regularRestricted U h.2.1 g v
  have fixed (k : G) : regularRestricted U h.2.1 k sumV = sumV := by
    unfold sumV
    rw [map_sum]
    simp_rw [← mul_apply_eq_comp, ← regularRestricted_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => regularRestricted U h.2.1 g v)
  have hm : (sumV : G → ℝ) ∈ regularFixed U :=
    ⟨sumV.property,fun g => congrArg Subtype.val (fixed g)⟩
  rw [nontrivial_real_irreducible_has_no_fixed_vectors h nt] at hm
  have hz : sumV = 0 := Subtype.ext (by simpa using hm)
  have he := congrArg (realRegularFunctional u) hz
  simpa only [sumV,map_sum,map_zero,ordinaryRealCoeff] using he

theorem ordinary_real_coeff_span_is_centered (h : RegularIrreducible U)
    (nt : ∃ a, regularRestricted U h.2.1 a ≠ 1)
    {f : G → ℝ} (hf : f ∈ realCoeffSpan h.2.1) : (∑ g : G, f g) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,v,rfl⟩ := hf
    exact regular_coefficient_sum_zero h nt u v
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp [Pi.add_apply,Finset.sum_add_distrib,ih₁,ih₂]
  | smul c f _ ih => simp [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,ih]

#print axioms ordinary_real_coeff_span_is_centered
end O53
