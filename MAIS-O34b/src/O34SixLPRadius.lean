import O34SixLPAttained

namespace O34
open Set Filter
open scoped Topology
noncomputable section
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

/-- The original factor four multiplies the maximum of six attained level-one
LP values; it is the coefficient of the actual full-class radius. -/
def AttainedLPRadius (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (R : ℝ → ℝ) : Prop :=
    (∀ k s, ∃ h, sixLPFeasible g l (x 0) (child x) h ∧
      signedCoordinateObjective k s h=signedLPValue g l (x 0) (child x) k s ∧
      ∀ y, sixLPFeasible g l (x 0) (child x) y →
        signedCoordinateObjective k s y ≤ signedCoordinateObjective k s h) ∧
    (∃ k s, signedLPValue g l (x 0) (child x) k s=maxLP g l (x 0) (child x)) ∧
    maxLP g l (x 0) (child x) = sSup (norm '' slopeLevel g l (x 0) (child x)) ∧
    ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0<δ n) →
      Tendsto (fun n => R (δ n)/δ n) atTop (𝓝 (4*maxLP g l (x 0) (child x)))

private theorem radius_lp_bridge (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (u : Theta)
    (hl : 0<l) (hp : ∃ i j, l≤g i j) (hn : ∃ i j, g i j≤ -l)
    (hu : forwardTangent l (x 0) (child x) u) (hunit : ‖u‖=1)
    (hc : 0<chartSlope g (x 0) (child x) u)
    (hmin : ∀ h, forwardTangent l (x 0) (child x) h → ‖h‖=1 →
        chartSlope g (x 0) (child x) u ≤ chartSlope g (x 0) (child x) h)
    (hR : ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0<δ n) →
      Tendsto (fun n => chartRadius g l x (δ n)/δ n) atTop
        (𝓝 (1/chartSlope g (x 0) (child x) u))) : AttainedLPRadius g l x (chartRadius g l x) := by
  obtain ⟨i,j,hi⟩ := hp
  obtain ⟨r,s,hs⟩ := hn
  have hp' : ∃ k, 0<baseV g (x 0) (child x) k :=
    ⟨(hard i,hard j),by simpa using hl.trans_le hi⟩
  have hn' : ∃ k, baseV g (x 0) (child x) k<0 :=
    ⟨(hard r,hard s),by simpa using hs.trans_lt (neg_lt_zero.mpr hl)⟩
  obtain ⟨ha,hmax,hval,hf⟩ := original_six_attained_lp_values g l (x 0) (child x) hp' hn' u hu hunit hc hmin
  exact ⟨ha,hmax,hval,fun δ hd hpos => hf.symm ▸ hR δ hd hpos⟩

theorem regular_radius_attained_six_lps (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0<l) (h3 : l≤1/3) (hx : x ∈ thetaSet l) (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l≤g i j) (hn : ∃ i j, g i j≤ -l)
    (d0 : g false true-g false false ≠ 0) (d1 : g true true-g true false ≠ 0)
    (he : ∃ j, g true j-g false j ≠ 0) : AttainedLPRadius g l x (chartRadius g l x) := by
  obtain ⟨u,hu,hunit,hc,hmin,hR⟩ := regular_full_radius_limit g hl h3 hx hg hp hn d0 d1 he
  exact radius_lp_bridge g l x u hl hp hn hu hunit hc hmin hR

theorem boundary_radius_attained_six_lps (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0<l) (h3 : l≤1/3) (hx : x ∈ thetaSet l) (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l≤g i j) (hn : ∃ i j, g i j≤ -l)
    (f : Bool) (hf : rowGap g f=0) (hv : rowGap g (!f)≠0)
    (he : ∃ j, colGap g j≠0) (hK : Companion l (child x (!f))={child x f})
    (hno : (colGap g false≠0 ∧ colGap g true≠0) ∨ Companion l (x 0)=∅) :
    AttainedLPRadius g l x (chartRadius g l x) := by
  obtain ⟨u,hu,hunit,hc,hmin,hR⟩ := boundary_full_radius_limit g hl h3 hx hg hp hn f hf hv he hK hno
  exact radius_lp_bridge g l x u hl hp hn hu hunit hc hmin hR

/-- Undo the exact original transpose chart used to build the reverse six LPs. -/
theorem attained_lps_reverse_transport (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta)
    (h : AttainedLPRadius (flipTable g) l x (chartRadius (flipTable g) l x)) :
    AttainedLPRadius (flipTable g) l x (reverseRadius g l x) := by
  convert h using 1
  funext δ
  exact reverseRadius_mirror g l x δ

#print axioms regular_radius_attained_six_lps
#print axioms boundary_radius_attained_six_lps
#print axioms attained_lps_reverse_transport
end
end O34
