import O34FullClassPolicy
import O34ReverseMirror

namespace O34
noncomputable section
open Set
open scoped BigOperators

theorem exact_pair_mixture_dot_products {I : Type*} [Fintype I]
    (v w q : I → ℝ) :
    exactPairMix v w q = (∑ i, q i * v i, ∑ i, q i * w i) := by
  classical
  apply Prod.ext <;> simp [exactPairMix]
  · change (AddMonoidHom.fst ℝ ℝ) _ = _
    rw [map_sum]
    rfl
  · change (AddMonoidHom.snd ℝ ℝ) _ = _
    rw [map_sum]
    rfl

theorem original_pair_gauge_equals_attained_mixture_cost {I : Type*}
    [Fintype I] [Nonempty I] (v w : I → ℝ) :
    ∃ q : FiniteMixture I,
      overlap (∑ i, q.val i * v i, ∑ i, q.val i * w i) = finitePairGauge v w ∧
      ∀ r : FiniteMixture I,
        overlap (∑ i, r.val i * v i, ∑ i, r.val i * w i) ≤ finitePairGauge v w := by
  obtain ⟨z,hz,hval⟩ := finite_pair_gauge_attains v w
  rw [← exact_pair_mixture_hull] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  refine ⟨⟨u,hu⟩, ?_, ?_⟩
  · simpa only [exact_pair_mixture_dot_products] using hval
  · intro r
    rw [← exact_pair_mixture_dot_products]
    have hv : exactPairMix v w r.val ∈ convexHull ℝ (range (fun i => (v i,w i))) := by
      rw [← exact_pair_mixture_hull]
      exact ⟨r.val,r.property,rfl⟩
    have hbd : BddAbove (overlap '' convexHull ℝ (range (fun i => (v i,w i)))) :=
      ((Set.finite_range _).isCompact_convexHull.image overlap_continuous).bddAbove
    exact le_csSup hbd ⟨_,hv,rfl⟩

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

local instance : Nonempty Profile := ⟨.hard0⟩

def reverseFullClassPolicyErrors (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) : Set ℝ :=
  (fun y : Theta => ‖y-x‖) '' {y ∈ thetaSet l |
    HasCommonFinitePolicy (chartR g x) (chartR g y) δ} ∪
  (fun _ : Theta => (1:ℝ)) '' {y ∈ thetaSet l |
    HasCommonFinitePolicy (chartR g x) (chartF g y) δ}

theorem original_reverse_full_class_policy_radius
    (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) :
    sSup (reverseFullClassPolicyErrors g l x δ) = reverseRadius g l x δ := by
  simp only [reverseFullClassPolicyErrors,reverseRadius,reverseRadiusErrors,
    common_finite_policy_iff_pair_gauge]

#print axioms original_reverse_full_class_policy_radius
#print axioms exact_pair_mixture_dot_products
#print axioms original_pair_gauge_equals_attained_mixture_cost
end
end O34
