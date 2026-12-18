import O34MultiplierRemoval
namespace O34
noncomputable section

def crossLinear (p : ℝ) : (ℝ×ℝ) →ₗ[ℝ] ℝ :=
  (1-p)^2 • LinearMap.fst ℝ ℝ ℝ - p^2 • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem crossLinear_apply (p : ℝ) (z : ℝ×ℝ) :
    crossLinear p z = (1-p)^2*z.1-p^2*z.2 := rfl

private theorem scalar_quadratic {x y p : ℝ} (h : 0 < x+y) :
    x*y/(x+y) ≤ (1-p)^2*x+p^2*y := by
  apply (div_le_iff₀ h).2
  nlinarith only [sq_nonneg ((1-p)*x-p*y)]

private theorem overlap_le_cross (z : ℝ×ℝ) (p q t : ℝ)
    (ht : 0 ≤ t) (hp : crossLinear p z ≤ t) (hq : crossLinear q z.swap ≤ t) :
    overlap z ≤ t := by
  unfold overlap
  split
  · exact ht
  · rename_i h
    have hneg : z.1*z.2 < 0 := lt_of_not_ge h
    rcases (mul_neg_iff.mp hneg) with h1 | h2
    · rcases h1 with ⟨hx,hy⟩
      rw [abs_of_neg hneg,abs_of_pos hx,abs_of_neg hy,← mul_neg]
      calc
        _ ≤ (1-p)^2*z.1+p^2*(-z.2) :=
          scalar_quadratic (add_pos hx (neg_pos.mpr hy))
        _ = crossLinear p z := by rw [crossLinear_apply]; ring
        _ ≤ t := hp
    · rcases h2 with ⟨hx,hy⟩
      rw [abs_of_neg hneg,abs_of_neg hx,abs_of_pos hy]
      have he : -(z.1*z.2)/(-z.1+z.2) = z.2*(-z.1)/(z.2 + -z.1) := by ring
      rw [he]
      calc
        _ ≤ (1-q)^2*z.2+q^2*(-z.1) :=
          scalar_quadratic (add_pos hy (neg_pos.mpr hx))
        _ = crossLinear q z.swap := by rw [crossLinear_apply]; simp; ring
        _ ≤ t := hq

def CrossEpigraph (g : Bool → Bool → ℝ) (q : PairParams) (pPlus pMinus t : ℝ) : Prop :=
  ∀ i j, crossLinear pPlus (point g q i j) ≤ t ∧
    crossLinear pMinus (point g q i j).swap ≤ t

/-- Exact weak direction of the PDF's 32 profile inequalities for its
actual fixed-utility overlap objective, not strong duality or minimax. -/
theorem regretD_le_of_cross_epigraph (g : Bool → Bool → ℝ) (q : PairParams)
    (pPlus pMinus t : ℝ) (ht : 0 ≤ t) (H : CrossEpigraph g q pPlus pMinus t) :
    regretD g q ≤ t := by
  let L : (ℝ×ℝ) →ₗ[ℝ] ℝ := crossLinear pPlus
  let R : (ℝ×ℝ) →ₗ[ℝ] ℝ := (1-pMinus)^2 • LinearMap.snd ℝ ℝ ℝ - pMinus^2 • LinearMap.fst ℝ ℝ ℝ
  have hL : convexHull ℝ (profilePairs g q) ⊆ L ⁻¹' Set.Iic t := by
    apply convexHull_min _ ((convex_Iic t).linear_preimage L)
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (H i j).1
  have hR : convexHull ℝ (profilePairs g q) ⊆ R ⁻¹' Set.Iic t := by
    apply convexHull_min _ ((convex_Iic t).linear_preimage R)
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (H i j).2
  unfold regretD
  let i : Profile × Profile := (.hard0,.hard0)
  let z := point g q i.1 i.2
  have hz : z ∈ convexHull ℝ (profilePairs g q) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hne : (overlap '' convexHull ℝ (profilePairs g q)).Nonempty := ⟨overlap z,z,hz,rfl⟩
  apply csSup_le hne
  rintro _ ⟨w,hw,rfl⟩
  exact overlap_le_cross w pPlus pMinus t ht (hL hw) (hR hw)

#print axioms regretD_le_of_cross_epigraph
end
end O34
