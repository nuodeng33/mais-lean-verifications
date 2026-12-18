import O53PhysicalResidualVector
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

def pairedAnchor (a b : G) (s : ℝ) : JointPhysicalRaw G :=
  EuclideanSpace.single ((0 : Fin 3), a) 1 +
  EuclideanSpace.single ((1 : Fin 3), b) s

def weightedMargins (q : G → G → G → ℝ) (z : JointPhysicalRaw G) : JointPhysicalRaw G :=
  ∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
    q a b c • packedMarginGradient z a b c

/-- The physical difference isolates exactly one input pair and one wrong
output; the two anchors have identical zero output-channel coordinates. -/
theorem paired_anchor_coordinate (q : G → G → G → ℝ) (a b c : G) (hc : c ≠ a*b) :
    (weightedMargins q (pairedAnchor a b 1) -
     weightedMargins q (pairedAnchor a b (-1))) ((2 : Fin 3), c) = -4*q a b c := by
  classical
  have term (i j k : G) :
      packedMarginGradient (pairedAnchor a b 1) i j k ((2 : Fin 3), c) -
      packedMarginGradient (pairedAnchor a b (-1)) i j k ((2 : Fin 3), c) =
      if i = a then if j = b then 4 * ((if c = i*j then 1 else 0) -
        (if c = k then 1 else 0)) else 0 else 0 := by
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      by_cases hck : c = k <;> by_cases hcm : c = i*j <;>
      simp [packedMarginGradient, packedX, packedY, pairedAnchor,
        hi, hj, hcm, hck] <;> split_ifs <;> ring
  change PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 × G => ℝ) ((2 : Fin 3), c) (weightedMargins q (pairedAnchor a b 1) - weightedMargins q (pairedAnchor a b (-1))) = _
  simp only [weightedMargins, map_sub, map_sum, map_smul, smul_eq_mul, PiLp.projₗ_apply]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, term]
  simp [hc, eq_comm] <;> ring

theorem paired_anchor_detects_all (q : G → G → G → ℝ)
    (diag : ∀ a b, q a b (a*b) = 0)
    (h : ∀ a b, weightedMargins q (pairedAnchor a b 1) =
      weightedMargins q (pairedAnchor a b (-1))) : q = 0 := by
  funext a b c
  change q a b c = 0
  by_cases hc : c = a*b
  · simpa [hc] using diag a b
  · have he := paired_anchor_coordinate q a b c hc
    rw [h a b, sub_self] at he
    have hz : (0 : ℝ) = -4 * q a b c := he
    linarith

#print axioms paired_anchor_coordinate
#print axioms paired_anchor_detects_all
end
end MAIS.O53
