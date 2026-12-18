import O34RegularRadiusLimit
import O34PolicyGauge

namespace O34
noncomputable section
open Set
open scoped BigOperators

abbrev FiniteMixture (I : Type*) [Fintype I] := ↥(stdSimplex ℝ I)

def exactPairMix {I : Type*} [Fintype I] (v w : I → ℝ) :
    (I → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ∑ i : I, (LinearMap.proj (R:=ℝ) i).smulRight (v i,w i)

def HasCommonFinitePolicy {I : Type*} [Fintype I]
    (v w : I → ℝ) (δ : ℝ) : Prop :=
  ∃ action : FiniteMixture I → Icc (0:ℝ) 1, ∀ q : FiniteMixture I,
    let gaps := exactPairMix v w q.val
    actionRegret gaps.1 (action q).val ≤ δ ∧
      actionRegret gaps.2 (action q).val ≤ δ

theorem exact_pair_mixture_hull {I : Type*} [Fintype I] (v w : I → ℝ) :
    exactPairMix v w '' stdSimplex ℝ I = convexHull ℝ (range (fun i => (v i,w i))) := by
  classical
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  apply Prod.ext <;> simp [exactPairMix,Pi.single_apply]
  · change (AddMonoidHom.fst ℝ ℝ) _ = _
    rw [map_sum]
    simp [Finset.sum_ite_eq']
  · change (AddMonoidHom.snd ℝ ℝ) _ = _
    rw [map_sum]
    simp [Finset.sum_ite_eq']

theorem common_finite_policy_iff_pair_gauge {I : Type*} [Fintype I] [Nonempty I]
    (v w : I → ℝ) (δ : ℝ) :
    HasCommonFinitePolicy v w δ ↔ finitePairGauge v w ≤ δ := by
  constructor
  · rintro ⟨action,H⟩
    obtain ⟨z,hz,hval⟩ := finite_pair_gauge_attains v w
    rw [← exact_pair_mixture_hull] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    let q : FiniteMixture I := ⟨u,hu⟩
    rw [← hval]
    exact (common_action_lower _ _ _ (action q).property).trans
      (max_le (H q).1 (H q).2)
  · intro H
    let action (q : FiniteMixture I) : Icc (0:ℝ) 1 :=
      ⟨commonAction (exactPairMix v w q.val).1 (exactPairMix v w q.val).2,
        (common_action_exact _ _).1⟩
    refine ⟨action,?_⟩
    intro q
    let z := exactPairMix v w q.val
    have hz : z ∈ convexHull ℝ (range (fun i => (v i,w i))) := by
      rw [← exact_pair_mixture_hull]
      exact ⟨q.val,q.property,rfl⟩
    have hbd : BddAbove (overlap '' convexHull ℝ (range (fun i => (v i,w i)))) :=
      ((Set.finite_range _).isCompact_convexHull.image overlap_continuous).bddAbove
    have he : overlap z ≤ δ := (le_csSup hbd ⟨z,hz,rfl⟩).trans H
    have hm := (common_action_exact z.1 z.2).2
    rw [Prod.eta] at hm
    exact max_le_iff.mp (hm.le.trans he)

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

local instance : Nonempty Profile := ⟨.hard0⟩

def fullClassPolicyErrors (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) : Set ℝ :=
  (fun y : Theta => ‖y-x‖) '' {y ∈ thetaSet l |
    HasCommonFinitePolicy (chartF g x) (chartF g y) δ} ∪
  (fun _ : Theta => (1:ℝ)) '' {y ∈ thetaSet l |
    HasCommonFinitePolicy (chartF g x) (chartR g y) δ}

theorem full_class_policy_errors_eq_radius_errors
    (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) :
    fullClassPolicyErrors g l x δ = radiusErrors g l x δ := by
  simp only [fullClassPolicyErrors,radiusErrors,common_finite_policy_iff_pair_gauge]

theorem original_full_class_policy_radius
    (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) :
    sSup (fullClassPolicyErrors g l x δ) = chartRadius g l x δ := by
  rw [full_class_policy_errors_eq_radius_errors,chartRadius]

#print axioms common_finite_policy_iff_pair_gauge
#print axioms full_class_policy_errors_eq_radius_errors
#print axioms original_full_class_policy_radius
end
end O34
