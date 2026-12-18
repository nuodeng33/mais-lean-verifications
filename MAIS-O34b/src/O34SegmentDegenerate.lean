import O34PairSegmentActual
namespace MAIS_O34Segment
noncomputable section

def c2 (u v : ℝ) := u*v*(v-u)
def c1 (A B u v : ℝ) := 2*u*v*(B-A)
def c0 (A B u v : ℝ) := u*B^2-v*A^2

theorem stationary_poly_identity (A B u v t : ℝ) :
    u*(B+v*t)^2-v*(A+u*t)^2 = c2 u v*t^2+c1 A B u v*t+c0 A B u v := by
  unfold c2 c1 c0
  ring

theorem stationary_poly_identically_zero_cases (A B u v : ℝ) :
    (c2 u v = 0 ∧ c1 A B u v = 0 ∧ c0 A B u v = 0) ↔
      (A = 0 ∧ u = 0) ∨ (B = 0 ∧ v = 0) ∨ (A = B ∧ u = v) ∨ (u = 0 ∧ v = 0) := by
  constructor
  · rintro ⟨h2,h1,h0⟩
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hu,hv⟩))
      · have H : v=0 ∨ A=0 := by simpa [c0,hu] using h0
        exact Or.inl ⟨H.resolve_left hv,hu⟩
    · by_cases hv : v = 0
      · have H : u*B^2=0 := by simpa [c0,hv] using h0
        exact Or.inr (Or.inl ⟨pow_eq_zero ((mul_eq_zero.mp H).resolve_left hu),hv⟩)
      · have he : v-u=0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hu hv)
        have he' : B-A=0 := (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv)
        exact Or.inr (Or.inr (Or.inl ⟨(sub_eq_zero.mp he').symm,(sub_eq_zero.mp he).symm⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [c2,c1,c0]

theorem stationary_linear_exact (A B u v t : ℝ) (h2 : c2 u v = 0)
    (h1 : c1 A B u v ≠ 0) :
    u*(B+v*t)^2-v*(A+u*t)^2 = 0 ↔ t = -c0 A B u v/c1 A B u v := by
  rw [stationary_poly_identity,h2,zero_mul,zero_add]
  constructor
  · intro h
    apply (eq_div_iff h1).2
    linarith
  · rintro rfl
    rw [mul_comm,div_mul_cancel₀ _ h1]
    ring

theorem stationary_constant_no_root (A B u v t : ℝ) (h2 : c2 u v = 0)
    (h1 : c1 A B u v = 0) (h0 : c0 A B u v ≠ 0) :
    u*(B+v*t)^2-v*(A+u*t)^2 ≠ 0 := by
  rw [stationary_poly_identity,h2,h1,zero_mul,zero_mul,zero_add,zero_add]
  exact h0

#print axioms stationary_poly_identity
#print axioms stationary_poly_identically_zero_cases
#print axioms stationary_linear_exact
#print axioms stationary_constant_no_root
end
end MAIS_O34Segment
