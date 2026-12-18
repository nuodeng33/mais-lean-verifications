import O34BoundaryRadiusLimit
namespace O34
noncomputable section
open Set Filter
open scoped Topology BigOperators
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

def profSwap : Prof ≃ Prof := Equiv.prodComm _ _

@[simp] theorem profSwap_twice (i : Prof) : profSwap (profSwap i) = i := by
  cases i; rfl

theorem chartF_flipTable (g : Bool → Bool → ℝ) (x : Theta) (i : Prof) :
    chartF (flipTable g) x i = chartR g x (profSwap i) := rfl
theorem chartR_flipTable (g : Bool → Bool → ℝ) (x : Theta) (i : Prof) :
    chartR (flipTable g) x i = chartF g x (profSwap i) := rfl

theorem finitePairGauge_reindex {I : Type*} (e : I ≃ I) (v w : I → ℝ) :
    finitePairGauge (v ∘ e) (w ∘ e) = finitePairGauge v w := by
  unfold finitePairGauge
  have he : range (fun i => ((v ∘ e) i,(w ∘ e) i)) = range (fun i => (v i,w i)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by simp [Function.comp_def]⟩
  rw [he]

theorem mixDot_reindex (v q : Prof → ℝ) :
    mixDot (v ∘ profSwap) (q ∘ profSwap) = mixDot v q := by
  exact Equiv.sum_comp profSwap (fun i => q i*v i)

theorem simplex_reindex (q : Prof → ℝ) :
    q ∘ profSwap ∈ stdSimplex ℝ Prof ↔ q ∈ stdSimplex ℝ Prof := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [Function.comp_def] using h.1 (profSwap i),
      (Equiv.sum_comp profSwap q).symm.trans h.2⟩
  · intro h
    exact ⟨fun i => h.1 (profSwap i),(Equiv.sum_comp profSwap q).trans h.2⟩

theorem zeroMixture_reindex (v q : Prof → ℝ) :
    q ∘ profSwap ∈ zeroMixture (v ∘ profSwap) ↔ q ∈ zeroMixture v := by
  change (q ∘ profSwap ∈ stdSimplex ℝ Prof ∧ mixDot (v ∘ profSwap) (q ∘ profSwap) = 0) ↔ _
  rw [simplex_reindex,mixDot_reindex]
  rfl

theorem zeroSupport_reindex (v z : Prof → ℝ) :
    zeroSupport (v ∘ profSwap) (z ∘ profSwap) = zeroSupport v z := by
  unfold zeroSupport
  congr 1
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    let r := q ∘ profSwap
    have hr : r ∘ profSwap = q := by funext i; simp [r,Function.comp_def]
    refine ⟨r,(zeroMixture_reindex v r).1 (hr.symm ▸ hq),?_⟩
    change |mixDot z r| = |mixDot (z ∘ profSwap) q|
    rw [← mixDot_reindex z r,hr]
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q ∘ profSwap,(zeroMixture_reindex v q).2 hq,?_⟩
    change |mixDot (z ∘ profSwap) (q ∘ profSwap)| = |mixDot z q|
    rw [mixDot_reindex]

def reverseJac (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (h : Theta) (ij : Prof) : ℝ :=
  profDerivative ij.2 *
    (response (g false true) (g true true) (b true) ij.1 -
      response (g false false) (g true false) (b false) ij.1) * h 0 +
    (1-rootWeight a ij.2)*profDerivative ij.1*(g true false-g false false)*h 1 +
    rootWeight a ij.2*profDerivative ij.1*(g true true-g false true)*h 2

theorem forwardJac_mirror (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (h : Theta) :
    forwardJac (flipTable g) a b h = reverseJac g a b h ∘ profSwap := rfl

def reverseSlope (g : Bool → Bool → ℝ) (x h : Theta) : ℝ :=
  zeroSupport (chartR g x) (reverseJac g (x 0) (child x) h)/4

theorem slope_mirror (g : Bool → Bool → ℝ) (x h : Theta) :
    chartSlope (flipTable g) (x 0) (child x) h = reverseSlope g x h := by
  change zeroSupport (chartF (flipTable g) x) (forwardJac (flipTable g) (x 0) (child x) h)/4 = _
  rw [show chartF (flipTable g) x = chartR g x ∘ profSwap from rfl,forwardJac_mirror,zeroSupport_reindex]
  rfl

def reverseRadiusErrors (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) : Set ℝ :=
  (fun y : Theta => ‖y-x‖) '' {y ∈ thetaSet l | finitePairGauge (chartR g x) (chartR g y) ≤ δ} ∪
  (fun _ : Theta => (1:ℝ)) '' {y ∈ thetaSet l | finitePairGauge (chartR g x) (chartF g y) ≤ δ}

def reverseRadius (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) : ℝ :=
  sSup (reverseRadiusErrors g l x δ)

theorem reverseRadius_mirror (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) (δ : ℝ) :
    reverseRadius g l x δ = chartRadius (flipTable g) l x δ := by
  unfold reverseRadius chartRadius reverseRadiusErrors radiusErrors
  have hS : {y ∈ thetaSet l | finitePairGauge (chartR g x) (chartR g y) ≤ δ} =
      {y ∈ thetaSet l | finitePairGauge (chartF (flipTable g) x) (chartF (flipTable g) y) ≤ δ} := by
    ext y
    change (y ∈ thetaSet l ∧ finitePairGauge (chartR g x) (chartR g y) ≤ δ) ↔
      (y ∈ thetaSet l ∧ finitePairGauge (chartR g x ∘ profSwap) (chartR g y ∘ profSwap) ≤ δ)
    rw [finitePairGauge_reindex]
  have hO : {y ∈ thetaSet l | finitePairGauge (chartR g x) (chartF g y) ≤ δ} =
      {y ∈ thetaSet l | finitePairGauge (chartF (flipTable g) x) (chartR (flipTable g) y) ≤ δ} := by
    ext y
    change (y ∈ thetaSet l ∧ finitePairGauge (chartR g x) (chartF g y) ≤ δ) ↔
      (y ∈ thetaSet l ∧ finitePairGauge (chartR g x ∘ profSwap) (chartF g y ∘ profSwap) ≤ δ)
    rw [finitePairGauge_reindex]
  rw [hS,hO]

theorem regular_reverse_full_radius_limit (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (d0 : colGap g false ≠ 0) (d1 : colGap g true ≠ 0)
    (he : ∃ j, rowGap g j ≠ 0) :
    ∃ u, forwardTangent l (x 0) (child x) u ∧ ‖u‖ = 1 ∧
      0 < reverseSlope g x u ∧
      (∀ h, forwardTangent l (x 0) (child x) h → ‖h‖ = 1 → reverseSlope g x u ≤ reverseSlope g x h) ∧
      ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < δ n) →
        Tendsto (fun n => reverseRadius g l x (δ n)/δ n) atTop (𝓝 (1/reverseSlope g x u)) := by
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  simpa only [reverseRadius_mirror,← slope_mirror g x] using
    regular_full_radius_limit (flipTable g) hl h3 hx (fun i j => hg j i)
      ⟨j,i,hij⟩ ⟨r,k,hkr⟩ d0 d1 he

theorem boundary_reverse_full_radius_limit (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (f : Bool) (hf : colGap g f = 0) (hv : colGap g (!f) ≠ 0)
    (he : ∃ j, rowGap g j ≠ 0) (hK : Companion l (child x (!f)) = {child x f})
    (hno : (rowGap g false ≠ 0 ∧ rowGap g true ≠ 0) ∨ Companion l (x 0) = ∅) :
    ∃ u, forwardTangent l (x 0) (child x) u ∧ ‖u‖ = 1 ∧
      0 < reverseSlope g x u ∧
      (∀ h, forwardTangent l (x 0) (child x) h → ‖h‖ = 1 → reverseSlope g x u ≤ reverseSlope g x h) ∧
      ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < δ n) →
        Tendsto (fun n => reverseRadius g l x (δ n)/δ n) atTop (𝓝 (1/reverseSlope g x u)) := by
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  simpa only [reverseRadius_mirror,← slope_mirror g x] using
    boundary_full_radius_limit (flipTable g) hl h3 hx (fun i j => hg j i)
      ⟨j,i,hij⟩ ⟨r,k,hkr⟩ f hf hv he hK hno

#print axioms zeroSupport_reindex
#print axioms reverseRadius_mirror
#print axioms regular_reverse_full_radius_limit
#print axioms boundary_reverse_full_radius_limit
end
end O34
