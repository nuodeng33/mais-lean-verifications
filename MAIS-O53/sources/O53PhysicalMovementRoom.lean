import O53GaussianPopulationCore

namespace MAIS.O53
noncomputable section

variable {G : Type*} [Fintype G]
abbrev JointPhysicalRaw (G : Type*) := EuclideanSpace ℝ (Fin 3 × G)

def embedRawTriple (p : RawTriple G) : JointPhysicalRaw G :=
  WithLp.toLp 2 fun z => if z.1 = 0 then p.1 z.2 else
    if z.1 = 1 then p.2.1 z.2 else p.2.2 z.2

theorem raw_sup_distance_is_at_most_joint_physical_distance (p q : RawTriple G) :
    dist p q ≤ ‖embedRawTriple p - embedRawTriple q‖ := by
  let x := embedRawTriple p - embedRawTriple q
  have a (g : G) : ‖p.1 g - q.1 g‖ ≤ ‖x‖ := by
    simpa [x,embedRawTriple] using PiLp.norm_apply_le x ((0:Fin 3),g)
  have b (g : G) : ‖p.2.1 g - q.2.1 g‖ ≤ ‖x‖ := by
    simpa [x,embedRawTriple] using PiLp.norm_apply_le x ((1:Fin 3),g)
  have c (g : G) : ‖p.2.2 g - q.2.2 g‖ ≤ ‖x‖ := by
    simpa [x,embedRawTriple] using PiLp.norm_apply_le x ((2:Fin 3),g)
  rw [Prod.dist_eq,Prod.dist_eq]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr a) ?_
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr b)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr c)

/-- Select a standardized shrink independently of initialization scale. This
does not assert the training displacement estimate; it consumes that
estimate, using the single physical norm rather than an unverified norm swap. -/
theorem choose_one_shrink_for_all_positive_initialization_scales
    (B C ε k : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hk : 0 < k) :
    ∃ s : ℝ, 0 < s ∧ s ≤ k ∧ ∀ τ : ℝ, 0 < τ →
      8 * B * (τ*s*C)^2 / τ ≤ τ*s*ε := by
  let a := 8*B*C^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let s := min k (ε/(a+1))
  have hpos : 0 < a+1 := by linarith
  have hs : 0 < s := lt_min hk (div_pos hε hpos)
  have hh : s*(a+1) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right _ _)
  have H : a*s ≤ ε := by nlinarith
  refine ⟨s,hs,min_le_left _ _,?_⟩
  intro τ hτ
  apply (div_le_iff₀ hτ).mpr
  calc
    8 * B * (τ * s * C)^2 = (τ^2*s)*(a*s) := by dsimp [a]; ring
    _ ≤ (τ^2*s)*ε := mul_le_mul_of_nonneg_left H (by positivity)
    _ = τ*s*ε*τ := by ring

#print axioms raw_sup_distance_is_at_most_joint_physical_distance
#print axioms choose_one_shrink_for_all_positive_initialization_scales
end
end MAIS.O53
