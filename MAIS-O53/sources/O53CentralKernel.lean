import O53ComplexSpanDescent

namespace O53
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G]

def centralKernel (f : G → ℝ) (x y : G) : ℝ := f (x * y⁻¹)

omit [Fintype G] in
theorem centralKernel_simultaneous_left (f : G → ℝ) (hf : SymmetricClassFunction f)
    (g x y : G) : centralKernel f (g*x) (g*y) = centralKernel f x y := by
  apply hf.1
  apply IsConj.symm
  refine isConj_iff.mpr ⟨g,?_⟩
  simp [mul_assoc]

omit [Fintype G] in
theorem centralKernel_symmetric (f : G → ℝ) (hf : SymmetricClassFunction f) (x y : G) :
    centralKernel f x y = centralKernel f y x := by
  unfold centralKernel
  rw [← hf.2 (y*x⁻¹)]
  simp

def centralAction (f v : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, centralKernel f x y * v y

theorem centralAction_faithful (f : G → ℝ)
    (zero : ∀ v, centralAction f v = 0) : f = 0 := by
  classical
  let δ : G → ℝ := fun y => if y = 1 then 1 else 0
  funext x
  have h := congrFun (zero δ) x
  simpa [centralAction, centralKernel, δ, mul_ite] using h

theorem centralAction_equivariant (f : G → ℝ) (hf : SymmetricClassFunction f)
    (v : G → ℝ) (g x : G) :
    centralAction f (fun y => v (g⁻¹*y)) (g*x) = centralAction f v x := by
  unfold centralAction
  let e : G ≃ G := Equiv.mulLeft g
  rw [← Equiv.sum_comp e (fun y => centralKernel f (g*x) y * v (g⁻¹*y))]
  apply Finset.sum_congr rfl
  intro y _
  change centralKernel f (g*x) (g*y) * v (g⁻¹*(g*y)) = centralKernel f x y * v y
  rw [centralKernel_simultaneous_left f hf]
  simp

theorem centralAction_selfAdjoint (f : G → ℝ) (hf : SymmetricClassFunction f)
    (u v : G → ℝ) :
      (∑ x : G, u x * centralAction f v x) =
      ∑ x : G, centralAction f u x * v x := by
  simp only [centralAction, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [centralKernel_symmetric f hf y x]
  ring

#print axioms centralAction_faithful
#print axioms centralAction_equivariant
#print axioms centralAction_selfAdjoint
end O53
