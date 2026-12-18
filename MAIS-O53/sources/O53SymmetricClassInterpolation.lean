import O53InverseOrbitObstruction
import Mathlib.Basic.Real.Basic

namespace O53
variable {G : Type*} [Group G]

private theorem inverse_conjugate {u v : G} (h : IsConj u v) : IsConj u⁻¹ v⁻¹ := by
  obtain ⟨c,hc⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨c, by simpa only [conj_inv] using congrArg Inv.inv hc⟩

def SymmetricClassFunction (f : G → ℝ) : Prop :=
  (∀ {u v : G}, IsConj u v → f u = f v) ∧ ∀ u : G, f u⁻¹ = f u

noncomputable def inverseClassIndicator (g x : G) : ℝ :=
  open Classical in if IsConj x g ∨ IsConj x g⁻¹ then 1 else 0

theorem inverseClassIndicator_is_symmetric (g : G) :
    SymmetricClassFunction (inverseClassIndicator g) := by
  classical
  constructor
  · intro u v h
    unfold inverseClassIndicator
    congr 1
    exact propext ⟨fun r => r.imp h.symm.trans h.symm.trans,
      fun r => r.imp h.trans h.trans⟩
  · intro u
    unfold inverseClassIndicator
    congr 1
    apply propext
    constructor
    · rintro (h|h)
      · exact Or.inr (by simpa only [inv_inv] using inverse_conjugate h)
      · exact Or.inl (by simpa only [inv_inv] using inverse_conjugate h)
    · rintro (h|h)
      · exact Or.inr (inverse_conjugate h)
      · exact Or.inl (by simpa only [inv_inv] using inverse_conjugate h)

theorem symmetric_class_interpolate_three [Fintype G]
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ x : G, x ≠ 1 ∧ ∀ a b c : ℝ, ∃ f : G → ℝ,
      SymmetricClassFunction f ∧ f 1 = a ∧ f g = b ∧ f x = c := by
  classical
  obtain ⟨x,hx,hxg,hxgi⟩ := two_distinct_nontrivial_inverse_class_orbits big g hg
  have hgx : ¬ IsConj g x := fun h => hxg h.symm
  have hgxi : ¬ IsConj g x⁻¹ := fun h => hxgi (by simpa only [inv_inv] using (inverse_conjugate h).symm)
  have hgi : g⁻¹ ≠ 1 := fun h => hg (inv_eq_one.mp h)
  have hxi : x⁻¹ ≠ 1 := fun h => hx (inv_eq_one.mp h)
  refine ⟨x,hx,fun a b c => ?_⟩
  let f := fun u : G => a * inverseClassIndicator 1 u +
    b * inverseClassIndicator g u + c * inverseClassIndicator x u
  refine ⟨f, ⟨?_,?_⟩, ?_,?_,?_⟩
  · intro u v h
    simp only [f,(inverseClassIndicator_is_symmetric 1).1 h,
      (inverseClassIndicator_is_symmetric g).1 h,(inverseClassIndicator_is_symmetric x).1 h]
  · intro u
    simp only [f,(inverseClassIndicator_is_symmetric 1).2 u,
      (inverseClassIndicator_is_symmetric g).2 u,(inverseClassIndicator_is_symmetric x).2 u]
  · simp [-isConj_iff,f,inverseClassIndicator,hg,hx]
  · simp [-isConj_iff,f,inverseClassIndicator,hg,hgx,hgxi,IsConj.refl]
  · simp [-isConj_iff,f,inverseClassIndicator,hx,hxg,hxgi,IsConj.refl]

theorem no_single_generator_with_constants [Fintype G]
    (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) (k : G → ℝ) :
    ¬ (∀ f : G → ℝ, SymmetricClassFunction f →
      ∃ u v : ℝ, ∀ y : G, f y = u + v * k y) := by
  intro all
  obtain ⟨x,_,witness⟩ := symmetric_class_interpolate_three big g hg
  obtain ⟨f,hf,hf₁,hfg,hfx⟩ := witness 0 0 1
  obtain ⟨u,v,h⟩ := all f hf
  have hu₁ := h 1
  have hug := h g
  have hux := h x
  rw [hf₁] at hu₁
  rw [hfg] at hug
  rw [hfx] at hux
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hu₁ hux
    exact zero_ne_one (hu₁.trans hux.symm)
  have hkg : k g = k 1 := by
    apply mul_left_cancel₀ hv
    exact add_left_cancel (hug.symm.trans hu₁)
  obtain ⟨j,hj,hj₁,hjg,_⟩ := witness 0 1 0
  obtain ⟨r,s,hs⟩ := all j hj
  have hr₁ := hs 1
  have hrg := hs g
  rw [hj₁] at hr₁
  rw [hjg,hkg] at hrg
  exact zero_ne_one (hr₁.trans hrg.symm)

#print axioms no_single_generator_with_constants
#print axioms symmetric_class_interpolate_three
end O53
