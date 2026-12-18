import O34PolicyScalar
import Mathlib.Analysis.Convex.StdSimplex
namespace O34
noncomputable section
open Set
open scoped BigOperators

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

abbrev Input := Profile × Profile
abbrev Mixture := ↥(stdSimplex ℝ Input)

def mixMap (g : Bool → Bool → ℝ) (p : PairParams) : (Input → ℝ) →ₗ[ℝ] (ℝ×ℝ) :=
  ∑ i : Input, (LinearMap.proj (R:=ℝ) i).smulRight (point g p i.1 i.2)

theorem mixture_hull_exact (g : Bool → Bool → ℝ) (p : PairParams) :
    (mixMap g p) '' stdSimplex ℝ Input = convexHull ℝ (profilePairs g p) := by
  classical
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp [mixMap,Pi.single_apply,Finset.sum_ite_eq']
  rfl

/-- One common policy on the entire mixture domain. No regularity,
measurability, or relation between different inputs is imposed by §5. -/
def HasCommonFamily (g : Bool → Bool → ℝ) (p : PairParams) (δ : ℝ) : Prop :=
  ∃ action : Mixture → Icc (0:ℝ) 1, ∀ q : Mixture,
    let v := mixMap g p q.val
    actionRegret v.1 (action q).val ≤ δ ∧ actionRegret v.2 (action q).val ≤ δ

private theorem overlap_abs_fst (z : ℝ×ℝ) : overlap z ≤ |z.1| := by
  unfold overlap
  split
  · exact abs_nonneg _
  · rename_i h
    have he : z.1 ≠ 0 := fun hz => h (by simp [hz])
    have hs : 0 < |z.1|+|z.2| := add_pos_of_pos_of_nonneg (abs_pos.mpr he) (abs_nonneg _)
    rw [abs_mul]
    apply (div_le_iff₀ hs).2
    nlinarith only [sq_nonneg |z.1|]

private theorem bounded_cost (g : Bool → Bool → ℝ) (p : PairParams) :
    BddAbove (overlap '' convexHull ℝ (profilePairs g p)) := by
  have hc : IsCompact (convexHull ℝ (profilePairs g p)) :=
    (Set.finite_range _).isCompact_convexHull
  obtain ⟨B,hB⟩ := (hc.image (continuous_fst.abs)).bddAbove
  refine ⟨B,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (overlap_abs_fst z).trans (hB ⟨z,hz,rfl⟩)

theorem common_policy_iff_regret_sublevel (g : Bool → Bool → ℝ) (p : PairParams) (δ : ℝ) :
    HasCommonFamily g p δ ↔ regretD g p ≤ δ := by
  constructor
  · rintro ⟨action,H⟩
    unfold regretD
    let i : Input := (.hard0,.hard0)
    let z := point g p i.1 i.2
    have hz : z ∈ convexHull ℝ (profilePairs g p) := subset_convexHull ℝ _ ⟨i,rfl⟩
    have hne : (overlap '' convexHull ℝ (profilePairs g p)).Nonempty := ⟨overlap z,z,hz,rfl⟩
    apply csSup_le hne
    rintro _ ⟨v,hv,rfl⟩
    rw [← mixture_hull_exact] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    let q : Mixture := ⟨w,hw⟩
    exact (common_action_lower _ _ _ (action q).property).trans
      (max_le (H q).1 (H q).2)
  · intro H
    let action (q : Mixture) : Icc (0:ℝ) 1 :=
      ⟨commonAction (mixMap g p q.val).1 (mixMap g p q.val).2,(common_action_exact _ _).1⟩
    refine ⟨action,?_⟩
    intro q
    let v := mixMap g p q.val
    have hv : v ∈ convexHull ℝ (profilePairs g p) := by
      rw [← mixture_hull_exact]
      exact ⟨q.val,q.property,rfl⟩
    have he : overlap v ≤ δ := (le_csSup (bounded_cost g p) ⟨v,hv,rfl⟩).trans H
    have hm := (common_action_exact v.1 v.2).2
    have hshape : (v.1,v.2) = v := Prod.eta _
    rw [hshape] at hm
    exact max_le_iff.mp (hm.le.trans he)

/-- The actual original opposing-graph common-policy question changes
from impossible to possible at the attained program threshold. -/
theorem original_common_policy_graph_threshold
    (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 < l) (h3 : l ≤ 1/3)
    (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ z ∈ programSet g l, ∀ δ,
      (∃ p, Feasible l p ∧ HasCommonFamily g p δ) ↔ level z ≤ δ := by
  obtain ⟨z,hz,q,hq,hval,hmin⟩ := exact_program_attained_graph_threshold g hl h3 hg hplus hminus
  refine ⟨z,hz,fun δ => ?_⟩
  constructor
  · rintro ⟨p,hp,H⟩
    exact (hmin p hp).trans ((common_policy_iff_regret_sublevel g p δ).1 H)
  · intro hδ
    exact ⟨q,hq,(common_policy_iff_regret_sublevel g q δ).2 (hval.le.trans hδ)⟩

#print axioms mixture_hull_exact
#print axioms common_policy_iff_regret_sublevel
#print axioms original_common_policy_graph_threshold
end
end O34
