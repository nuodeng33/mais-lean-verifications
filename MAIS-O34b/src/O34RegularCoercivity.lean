import O34ChartFirstOrder
import Mathlib.Topology.MetricSpace.ProperSpace
namespace O34
noncomputable section
open Set Metric
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def hard : Bool → Profile | false => .hard0 | true => .hard1

@[simp] theorem baseV_hard (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (x y : Bool) :
    baseV g a b (hard x,hard y) = g x y := by
  cases x <;> cases y <;> simp [baseV,hard,forward,rootWeight,response]

@[simp] theorem forwardJac_hard (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (h : Fin 3 → ℝ) (x y : Bool) :
    forwardJac g a b h (hard x,hard y) = 0 := by
  cases x <;> cases y <;> simp [forwardJac,hard,profDerivative]

theorem regular_forward_kernel (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (h : Fin 3 → ℝ)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (hd0 : g false true-g false false ≠ 0) (hd1 : g true true-g true false ≠ 0)
    (he : ∃ y, g true y-g false y ≠ 0)
    (hzero : zeroSupport (baseV g a b) (forwardJac g a b h) = 0) : h = 0 := by
  obtain ⟨xp,yp,hp⟩ := hplus
  obtain ⟨xn,yn,hn⟩ := hminus
  let V := baseV g a b
  let Z := forwardJac g a b h
  let i : Profile×Profile := (hard xp,hard yp)
  let j : Profile×Profile := (hard xn,hard yn)
  have hi : 0 < V i := by simpa [V,i] using hp
  have hj : V j < 0 := by simpa [V,j] using hn
  have hZi : Z i = 0 := by simp [Z,i]
  have hZj : Z j = 0 := by simp [Z,j]
  obtain ⟨h0,hpair⟩ := (zeroSupport_le_iff_exact_tie_tests V Z 0 ⟨i,hi⟩ ⟨j,hj⟩).1 hzero.le
  have H (k : Profile×Profile) : Z k = 0 := by
    rcases lt_trichotomy (V k) 0 with hk | hk | hk
    · have hp := hpair i k hi hk
      have hE : tieValue V Z i k = 0 := abs_nonpos_iff.mp hp
      unfold tieValue at hE
      have hh := (div_eq_zero_iff.mp hE).resolve_right (by linarith)
      rw [hZi, mul_zero,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left hi.ne'
    · exact abs_nonpos_iff.mp (h0 k hk)
    · have hp := hpair k j hk hj
      have hE : tieValue V Z k j = 0 := abs_nonpos_iff.mp hp
      unfold tieValue at hE
      have hh := (div_eq_zero_iff.mp hE).resolve_right (by linarith)
      rw [hZj,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hj.ne)
  have hb0 : h 1 = 0 := by
    have hh := H (.hard0,.idle)
    simp [Z,forwardJac,rootWeight,profDerivative] at hh
    exact hh.resolve_left hd0
  have hb1 : h 2 = 0 := by
    have hh := H (.hard1,.idle)
    simp [Z,forwardJac,rootWeight,profDerivative] at hh
    exact hh.resolve_left hd1
  obtain ⟨y,he⟩ := he
  have ha : h 0 = 0 := by
    have H' := H (.idle,hard y)
    have hh : g true y-g false y = 0 ∨ h 0 = 0 := by
      cases y <;> simpa [Z,forwardJac,hard,rootWeight,profDerivative,response] using H'
    exact hh.resolve_left he
  funext x
  fin_cases x <;> assumption

theorem regular_forward_min_unit_slope
    (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (hbase : ForwardFeasible l a b) (hcap : l ≤ 1/3)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0)
    (hd0 : g false true-g false false ≠ 0) (hd1 : g true true-g true false ≠ 0)
    (he : ∃ y, g true y-g false y ≠ 0) :
    ∃ h₀, forwardTangent l a b h₀ ∧ ‖h₀‖ = 1 ∧
      0 < zeroSupport (baseV g a b) (forwardJac g a b h₀)/4 ∧
      ∀ h, forwardTangent l a b h → ‖h‖ = 1 →
        zeroSupport (baseV g a b) (forwardJac g a b h₀)/4 ≤
          zeroSupport (baseV g a b) (forwardJac g a b h)/4 := by
  classical
  let S := sphere (0 : Fin 3 → ℝ) 1 ∩ {h | forwardTangent l a b h}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right (forwardTangent_closed l a b)
  let r : ℝ := if a = l then 1 else -1
  let e : Fin 3 → ℝ := Pi.single 0 r
  have hr : |r| = 1 := by unfold r; split <;> norm_num
  have hn' : ‖e‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
      intro i
      by_cases h : i = 0
      · subst i; simpa [e,Real.norm_eq_abs,hr]
      · simp [e,Pi.single_apply,h]
    · have H := norm_le_pi_norm e 0
      simpa [e,Real.norm_eq_abs,hr] using H
  have rlo : a = l → 0 ≤ r := by intro h; simp [r,h]
  have rhi : a = 1-l → r ≤ 0 := by
    intro h
    have hn : a ≠ l := by intro he; linarith
    simp [r,hn]
  have ht : forwardTangent l a b e := by
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · simpa [e] using rlo
    · simpa [e] using rhi
    · simp [tangentBox,e,Pi.single_apply]
    · simp [tangentBox,e,Pi.single_apply]
    · simp [e,Pi.single_apply]
    · simp [e,Pi.single_apply]
  have hS : S.Nonempty := ⟨e,by simpa [S,dist_eq_norm] using And.intro hn' ht⟩
  obtain ⟨xp,yp,hp⟩ := hplus
  obtain ⟨xn,yn,hn⟩ := hminus
  have hsv : Continuous (zeroSupport (baseV g a b)) :=
    zeroSupport_continuous _ ⟨(hard xp,hard yp),by simpa using hp⟩ ⟨(hard xn,hard yn),by simpa using hn⟩
  have hj : Continuous (forwardJac g a b) := by
    apply continuous_pi
    intro i
    unfold forwardJac
    fun_prop
  have Hc : Continuous (fun h => zeroSupport (baseV g a b) (forwardJac g a b h)/4) :=
    (hsv.comp hj).div_const _
  obtain ⟨h₀,h₀S,H⟩ := hc.exists_isMinOn hS Hc.continuousOn
  have hs0 : ‖h₀‖ = 1 := by simpa [dist_eq_norm] using h₀S.1
  refine ⟨h₀,h₀S.2,hs0,?_,?_⟩
  · apply div_pos _ (by norm_num)
    obtain ⟨u,_,hu⟩ := zeroSupport_attains (baseV g a b) (forwardJac g a b h₀)
      ⟨(hard xp,hard yp),by simpa using hp⟩ ⟨(hard xn,hard yn),by simpa using hn⟩
    have hnon : 0 ≤ zeroSupport (baseV g a b) (forwardJac g a b h₀) := hu ▸ abs_nonneg _
    by_contra! hzero
    have hz := regular_forward_kernel g a b h₀ ⟨xp,yp,hp⟩ ⟨xn,yn,hn⟩ hd0 hd1 he (le_antisymm hzero hnon)
    simp [hz] at hs0
  · intro h hh hnorm
    exact H (by simpa [S,dist_eq_norm] using And.intro hnorm hh)

#print axioms regular_forward_kernel
#print axioms regular_forward_min_unit_slope
end
end O34
