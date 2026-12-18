import O53DistinctActualRealBlocks

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]
variable {U V : Submodule ℝ (G → ℝ)}

theorem nonzero_intertwiner_gives_equivalence (hu : RegularIrreducible U)
    (hv : RegularIrreducible V) (T : U →ₗ[ℝ] V)
    (comm : RegularIntertwines hu.2.1 hv.2.1 T) (nz : T ≠ 0) :
    ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap := by
  let K := (LinearMap.ker T).map U.subtype
  let J := (LinearMap.range T).map V.subtype
  have kU : K ≤ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have jV : J ≤ V := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have kstable : RegularStable K := by
    intro g x hx
    obtain ⟨u,huK,rfl⟩ := hx
    refine ⟨regularRestricted U hu.2.1 g u, ?_, rfl⟩
    change T (regularRestricted U hu.2.1 g u) = 0
    rw [comm,LinearMap.mem_ker.mp huK,map_zero]
  have jstable : RegularStable J := by
    intro g x hx
    obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx
    refine ⟨T (regularRestricted U hu.2.1 g u), ⟨_,rfl⟩,?_⟩
    rw [comm]
    rfl
  have kb : K = ⊥ := by
    by_contra h
    have same := hu.2.2 K kU h kstable
    apply nz
    apply LinearMap.ext
    intro x
    have hx : (x : G → ℝ) ∈ K := same.symm ▸ x.property
    obtain ⟨y,hy,eq⟩ := hx
    have eq' : y = x := Subtype.ext eq
    simpa only [eq',LinearMap.zero_apply] using LinearMap.mem_ker.mp hy
  have jt : J = V := by
    apply hv.2.2 J jV ?_ jstable
    intro hj
    apply nz
    apply LinearMap.ext
    intro x
    have hx : ((T x : V) : G → ℝ) ∈ J := ⟨T x,⟨x,rfl⟩,rfl⟩
    have hz : ((T x : V) : G → ℝ) = 0 := by simpa [hj] using hx
    exact Subtype.ext hz
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro x hx
    have hm : (x : G → ℝ) ∈ K := ⟨x,hx,rfl⟩
    have hz : (x : G → ℝ) = 0 := by simpa [kb] using hm
    have he : x = 0 := Subtype.ext hz
    simpa [he]
  have sur : Function.Surjective T := by
    intro x
    have hx : (x : G → ℝ) ∈ J := jt.symm ▸ x.property
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩
  exact ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩,comm⟩

def averageRegularMap (hu : RegularStable U) (hv : RegularStable V) (T : U →ₗ[ℝ] V) :
    U →ₗ[ℝ] V :=
  ∑ g : G, (regularRestricted V hv g).comp (T.comp (regularRestricted U hu g⁻¹))

theorem averageRegularMap_intertwines (hu : RegularStable U) (hv : RegularStable V)
    (T : U →ₗ[ℝ] V) : RegularIntertwines hu hv (averageRegularMap hu hv T) := by
  intro k u
  simp only [averageRegularMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft k)
    (fun g => regularRestricted V hv g (T (regularRestricted U hu g⁻¹
      (regularRestricted U hu k u))))]
  apply Finset.sum_congr rfl
  intro g _
  change regularRestricted V hv (k*g) (T (regularRestricted U hu (k*g)⁻¹
    (regularRestricted U hu k u))) = _
  rw [show regularRestricted U hu (k*g)⁻¹ (regularRestricted U hu k u) =
      regularRestricted U hu g⁻¹ u by
    rw [← mul_apply_eq_comp, ← regularRestricted_mul]
    simp [mul_assoc]]
  rw [regularRestricted_mul,mul_apply_eq_comp]

theorem averageRegularMap_eq_zero_of_nonisomorphic (hu : RegularIrreducible U)
    (hv : RegularIrreducible V)
    (notIso : ¬ ∃ e : U ≃ₗ[ℝ] V, RegularIntertwines hu.2.1 hv.2.1 e.toLinearMap)
    (T : U →ₗ[ℝ] V) : averageRegularMap hu.2.1 hv.2.1 T = 0 := by
  by_contra hn
  exact notIso (nonzero_intertwiner_gives_equivalence hu hv _
    (averageRegularMap_intertwines hu.2.1 hv.2.1 T) hn)

#print axioms averageRegularMap_eq_zero_of_nonisomorphic
end O53
