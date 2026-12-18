import O34SingularPositiveLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace O34
noncomputable section
open Set Filter
open scoped Topology

def NoOppositeFlat (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) : Prop :=
  (colGap g false ≠ 0 ∧ colGap g true ≠ 0) ∨ Companion l (x 0) = ∅

def CaseA (g : Bool → Bool → ℝ) (l : ℝ) (_x : Theta) : Prop :=
  ∃ f c, rowGap g f = 0 ∧ colGap g c = 0 ∧ (Companion l (_x 0)).Nonempty

def CaseB (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) : Prop :=
  ∃ f, rowGap g f = 0 ∧ rowGap g (!f) ≠ 0 ∧ NoOppositeFlat g l x ∧
    Companion l (child x (!f)) ≠ {child x f}

def CaseC (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) : Prop :=
  (rowGap g false ≠ 0 ∧ rowGap g true ≠ 0) ∨
    ∃ f, rowGap g f = 0 ∧ rowGap g (!f) ≠ 0 ∧ NoOppositeFlat g l x ∧
      Companion l (child x (!f)) = {child x f}

def LinearRadiusLimit (R : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < δ n) →
    Tendsto (fun n => R (δ n)/δ n) atTop (𝓝 c)

def PositiveRadiusLimit (R : ℝ → ℝ) : Prop :=
  0 < R 0 ∧ ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → (∀ᶠ n in atTop, 0 ≤ δ n) →
    Tendsto (fun n => R (δ n)) atTop (𝓝 (R 0))

private theorem flat_unique {g : Bool → Bool → ℝ} {f t : Bool}
    (h0 : rowGap g f = 0) (h1 : rowGap g (!f) ≠ 0) (ht : rowGap g t = 0) : f = t := by
  cases f <;> cases t <;> simp_all

private theorem ambiguity_incompatible_noOpp {g : Bool → Bool → ℝ} {l : ℝ} {x : Theta}
    (h : CaseA g l x) (hno : NoOppositeFlat g l x) : False := by
  obtain ⟨_,c,_,hc,hK⟩ := h
  rcases hno with ⟨h0,h1⟩ | e
  · cases c
    · exact h0 hc
    · exact h1 hc
  · rw [e] at hK
    exact not_nonempty_empty hK

theorem trichotomy_pairwise (g : Bool → Bool → ℝ) (l : ℝ) (x : Theta) :
    (CaseA g l x → ¬CaseB g l x) ∧ (CaseA g l x → ¬CaseC g l x) ∧
      (CaseB g l x → ¬CaseC g l x) := by
  refine ⟨?_,?_,?_⟩
  · intro h ⟨_,_,_,hno,_⟩
    exact ambiguity_incompatible_noOpp h hno
  · intro h hC
    rcases hC with ⟨h0,h1⟩ | ⟨_,_,_,hno,_⟩
    · obtain ⟨f,_,hf,_,_⟩ := h
      cases f
      · exact h0 hf
      · exact h1 hf
    · exact ambiguity_incompatible_noOpp h hno
  · rintro ⟨f,hf,hv,_,hK⟩ hC
    rcases hC with ⟨h0,h1⟩ | ⟨t,ht,_,_,hK'⟩
    · cases f
      · exact h0 hf
      · exact h1 hf
    · cases flat_unique hf hv ht
      exact hK hK'

theorem original_forward_radius_trichotomy (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (hM6row : l ≤ max |rowGap g false| |rowGap g true|)
    (hM6col : l ≤ max |colGap g false| |colGap g true|) :
    (CaseA g l x ∧ ∀ δ ≥ 0, chartRadius g l x δ = 1) ∨
    (CaseB g l x ∧ PositiveRadiusLimit (chartRadius g l x)) ∨
    (CaseC g l x ∧ LinearRadiusLimit (chartRadius g l x)) := by
  classical
  have he : ∃ j, colGap g j ≠ 0 := by
    by_cases h : colGap g false = 0
    · refine ⟨true,?_⟩
      intro hh
      simp [h,hh] at hM6col
      linarith
    · exact ⟨false,h⟩
  by_cases H : rowGap g false ≠ 0 ∧ rowGap g true ≠ 0
  · obtain ⟨u,_,_,hC,_,HL⟩ := regular_full_radius_limit g hl h3 hx hg hp hn H.1 H.2 he
    exact Or.inr (Or.inr ⟨Or.inl H,1/chartSlope g (x 0) (child x) u,div_pos one_pos hC,HL⟩)
  · obtain ⟨f,hf,hv⟩ : ∃ f, rowGap g f = 0 ∧ rowGap g (!f) ≠ 0 := by
      push_neg at H
      by_cases h : rowGap g false = 0
      · refine ⟨false,h,?_⟩
        intro hh
        change rowGap g true = 0 at hh
        simp [h,hh] at hM6row
        linarith
      · exact ⟨true, H h,h⟩
    by_cases hno : NoOppositeFlat g l x
    · by_cases hK : Companion l (child x (!f)) = {child x f}
      · obtain ⟨u,_,_,hC,_,HL⟩ := boundary_full_radius_limit g hl h3 hx hg hp hn f hf hv he hK hno
        exact Or.inr (Or.inr ⟨Or.inr ⟨f,hf,hv,hno,hK⟩,1/chartSlope g (x 0) (child x) u,
          div_pos one_pos hC,HL⟩)
      · exact Or.inr (Or.inl ⟨⟨f,hf,hv,hno,hK⟩,
          singular_positive_radius_right_limit g hl hg hp hn hx f hf hv he hno hK⟩)
    · unfold NoOppositeFlat at hno
      push_neg at hno
      obtain ⟨c,hc⟩ : ∃ c, colGap g c = 0 := by
        by_cases h : colGap g false = 0
        · exact ⟨false,h⟩
        · exact ⟨true,hno.1 h⟩
      have hK : (Companion l (x 0)).Nonempty := hno.2
      exact Or.inl ⟨⟨f,c,hf,hc,hK⟩,fun δ hδ =>
        singular_ambiguity_radius_one g hl hx hg hp hn f c hf hc hK hδ⟩

theorem original_reverse_radius_trichotomy (g : Bool → Bool → ℝ) {l : ℝ} {x : Theta}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hx : x ∈ thetaSet l)
    (hg : ∀ i j, g i j ∈ Icc (-1:ℝ) 1)
    (hp : ∃ i j, l ≤ g i j) (hn : ∃ i j, g i j ≤ -l)
    (hM6row : l ≤ max |rowGap g false| |rowGap g true|)
    (hM6col : l ≤ max |colGap g false| |colGap g true|) :
    (CaseA (flipTable g) l x ∧ ∀ δ ≥ 0, reverseRadius g l x δ = 1) ∨
    (CaseB (flipTable g) l x ∧ PositiveRadiusLimit (reverseRadius g l x)) ∨
    (CaseC (flipTable g) l x ∧ LinearRadiusLimit (reverseRadius g l x)) := by
  obtain ⟨i,j,hij⟩ := hp
  obtain ⟨k,r,hkr⟩ := hn
  have h := original_forward_radius_trichotomy (flipTable g) hl h3 hx
    (fun i j => hg j i) ⟨j,i,hij⟩ ⟨r,k,hkr⟩ hM6col hM6row
  have hR : reverseRadius g l x = chartRadius (flipTable g) l x :=
    funext (reverseRadius_mirror g l x)
  rw [hR]
  exact h


theorem no_fractional_positive_finite_limit (R : ℝ → ℝ)
    (hR : PositiveRadiusLimit R ∨ LinearRadiusLimit R)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ n in atTop, 0 < δ n)
    (C : ℝ) (hC : 0 < C) :
    ¬ Tendsto (fun n => R (δ n)/(δ n)^α) atTop (𝓝 C) := by
  intro H
  have powzero (e : ℝ) (he : 0 < e) :
      Tendsto (fun n => (δ n)^e) atTop (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const he.le).tendsto (0:ℝ)).comp hδ
    simpa [Function.comp_def,Real.zero_rpow he.ne'] using hh
  rcases hR with ⟨hR0,hlim⟩ | ⟨c,hc,hlim⟩
  · have Hmult : Tendsto (fun n => (R (δ n)/(δ n)^α)*(δ n)^α) atTop (𝓝 0) := by
      simpa using H.mul (powzero α hα)
    have Heq : ∀ᶠ n in atTop, (R (δ n)/(δ n)^α)*(δ n)^α = R (δ n) :=
      hδ0.mono fun n hn => div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne'
    have Hzero := Hmult.congr' Heq
    exact (ne_of_gt hR0) (tendsto_nhds_unique (hlim δ hδ (hδ0.mono fun _ h => h.le)) Hzero)
  · have hc' := hlim δ hδ hδ0
    have Hmult : Tendsto (fun n => (R (δ n)/δ n)*(δ n)^((1:ℝ)-α)) atTop (𝓝 0) := by
      simpa using hc'.mul (powzero _ (sub_pos.mpr hα1))
    have Heq : ∀ᶠ n in atTop, (R (δ n)/δ n)*(δ n)^((1:ℝ)-α) = R (δ n)/(δ n)^α := by
      filter_upwards [hδ0] with n hn
      have hh : (δ n)^α*(δ n)^((1:ℝ)-α) = δ n := by
        rw [← Real.rpow_add hn,show α+(1-α)=1 by ring,Real.rpow_one]
      field_simp [hn.ne',(Real.rpow_pos_of_pos hn α).ne']
      nlinarith only [congrArg (fun t : ℝ => t * R (δ n)) hh]
    have Hzero := Hmult.congr' Heq
    exact (ne_of_gt hC) (tendsto_nhds_unique H Hzero)

theorem trichotomy_no_fractional_limit (R : ℝ → ℝ)
    (h : (∀ δ ≥ 0, R δ = 1) ∨ PositiveRadiusLimit R ∨ LinearRadiusLimit R)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ n in atTop, 0 < δ n)
    (C : ℝ) (hC : 0 < C) :
    ¬ Tendsto (fun n => R (δ n)/(δ n)^α) atTop (𝓝 C) := by
  apply no_fractional_positive_finite_limit R _ α hα hα1 δ hδ hδ0 C hC
  rcases h with hc | hc
  · left
    have hr0 := hc 0 le_rfl
    refine ⟨by rw [hr0]; norm_num,?_⟩
    intro δ _ hd0
    rw [hr0]
    exact tendsto_const_nhds.congr' (hd0.mono fun n hn => (hc (δ n) hn).symm)
  · exact hc

#print axioms trichotomy_pairwise
#print axioms original_forward_radius_trichotomy
#print axioms original_reverse_radius_trichotomy
#print axioms trichotomy_no_fractional_limit
end
end O34
