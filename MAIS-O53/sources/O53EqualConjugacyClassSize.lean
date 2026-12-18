import Mathlib.Data.Nat.Basic

/- A numerical obstruction for the inversion-orbit argument: if the
   nonidentity part has one or two classes of a common size dividing
   the group order, their common size must be one. -/
theorem o53_equal_class_size_one (order size classes : ℕ)
    (hcard : order = 1 + classes * size) (hdvd : size ∣ order) :
    size = 1 := by
  have hmul : size ∣ classes * size := ⟨classes, Nat.mul_comm classes size⟩
  have h : size ∣ 1 + classes * size := hcard ▸ hdvd
  have hone : size ∣ 1 := (Nat.dvd_add_iff_left hmul).mpr h
  exact Nat.dvd_one.mp hone

theorem o53_at_most_two_equal_classes (order size classes : ℕ)
    (hcard : order = 1 + classes * size) (hdvd : size ∣ order)
    (hupper : classes ≤ 2) : order ≤ 3 := by
  rw [o53_equal_class_size_one order size classes hcard hdvd, Nat.mul_one] at hcard
  exact hcard.symm ▸ Nat.add_le_add_left hupper 1

#print axioms o53_equal_class_size_one
#print axioms o53_at_most_two_equal_classes
