import O34SaturatedRegret
namespace O34
noncomputable section

def point (g : Bool → Bool → ℝ) (p : PairParams) (α β : Profile) : ℝ × ℝ :=
  (forward g p.a p.u α β, reverse g p.b p.v α β)

def prodVal (g : Bool → Bool → ℝ) (p : PairParams) (α β : Profile) : ℝ :=
  forward g p.a (fun _ => p.b) α β

def mix (t : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ := (1-t) • x + t • y

def contract (p : PairParams) (t s : ℝ) : PairParams :=
  ⟨p.a,p.b,fun x => p.b+t*(p.u x-p.b),fun y => p.a+s*(p.v y-p.a)⟩

private theorem mix_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {x y : ℝ × ℝ}
    (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mix t x y ∈ C :=
  hC hx hy (sub_nonneg.mpr h1) h0 (by ring)

private theorem weight_range {l z : ℝ} (hl : 0 ≤ l) (h : Box l z) (p : Profile) :
    0 ≤ rootWeight z p ∧ rootWeight z p ≤ 1 := by
  have h0 := h.1
  have h1 := h.2
  cases p <;> simp [rootWeight] <;> constructor <;> linarith

theorem product_profile_eq (g : Bool → Bool → ℝ) (p : PairParams) (α β : Profile) :
    prodVal g p α β = reverse g p.b (fun _ => p.a) α β := by
  cases α <;> cases β <;> simp [prodVal,forward,reverse,rootWeight,response] <;> ring

private theorem point_mem (g : Bool → Bool → ℝ) (p : PairParams) (α β : Profile) :
    point g p α β ∈ convexHull ℝ (profilePairs g p) :=
  subset_convexHull ℝ _ ⟨(α,β),rfl⟩

private theorem hyForward (g : Bool → Bool → ℝ) (p : PairParams) {l : ℝ}
    (hl : 0 ≤ l) (ha : Box l p.a) (α β : Profile) :
    (forward g p.a p.u α β, prodVal g p α β) ∈ convexHull ℝ (profilePairs g p) := by
  cases α
  · have h := point_mem g p .hard0 β
    rw [product_profile_eq]
    simpa [point, prodVal, forward, reverse, rootWeight, response] using h
  · have h := point_mem g p .hard1 β
    rw [product_profile_eq]
    simpa [point, prodVal, forward, reverse, rootWeight, response] using h
  · have hr := weight_range hl ha Profile.idle
    have h := mix_mem (convex_convexHull ℝ _) (point_mem g p .hard0 β)
      (point_mem g p .hard1 β) hr.1 hr.2
    convert h using 1 <;> cases β <;> simp [point,prodVal,mix,forward,reverse,rootWeight,response] <;> ring
  · have hr := weight_range hl ha Profile.flip
    have h := mix_mem (convex_convexHull ℝ _) (point_mem g p .hard0 β)
      (point_mem g p .hard1 β) hr.1 hr.2
    convert h using 1 <;> cases β <;> simp [point,prodVal,mix,forward,reverse,rootWeight,response] <;> ring

private theorem hyReverse (g : Bool → Bool → ℝ) (p : PairParams) {l : ℝ}
    (hl : 0 ≤ l) (hb : Box l p.b) (α β : Profile) :
    (prodVal g p α β, reverse g p.b p.v α β) ∈ convexHull ℝ (profilePairs g p) := by
  cases β
  · have h := point_mem g p α .hard0
    simpa [point, prodVal, forward, reverse, rootWeight, response] using h
  · have h := point_mem g p α .hard1
    simpa [point, prodVal, forward, reverse, rootWeight, response] using h
  · have hr := weight_range hl hb Profile.idle
    have h := mix_mem (convex_convexHull ℝ _) (point_mem g p α .hard0)
      (point_mem g p α .hard1) hr.1 hr.2
    convert h using 1 <;> cases α <;> simp [point,prodVal,mix,forward,reverse,rootWeight,response] <;> ring
  · have hr := weight_range hl hb Profile.flip
    have h := mix_mem (convex_convexHull ℝ _) (point_mem g p α .hard0)
      (point_mem g p α .hard1) hr.1 hr.2
    convert h using 1 <;> cases α <;> simp [point,prodVal,mix,forward,reverse,rootWeight,response] <;> ring

private theorem hyBoth (g : Bool → Bool → ℝ) (p : PairParams) {l : ℝ}
    (hl : 0 ≤ l) (ha : Box l p.a) (hb : Box l p.b) (α β : Profile) :
    (prodVal g p α β, prodVal g p α β) ∈ convexHull ℝ (profilePairs g p) := by
  have hβ := weight_range hl hb β
  have h0 := mix_mem (convex_convexHull ℝ _) (point_mem g p .hard0 .hard0)
    (point_mem g p .hard0 .hard1) hβ.1 hβ.2
  have h1 := mix_mem (convex_convexHull ℝ _) (point_mem g p .hard1 .hard0)
    (point_mem g p .hard1 .hard1) hβ.1 hβ.2
  have hα := weight_range hl ha α
  have h := mix_mem (convex_convexHull ℝ _) h0 h1 hα.1 hα.2
  convert h using 1 <;> cases α <;> cases β <;>
    simp [point,prodVal,mix,forward,reverse,rootWeight,response] <;> ring

theorem contraction_profile_hull_subset (g : Bool → Bool → ℝ) (p : PairParams) {l t s : ℝ}
    (hl : 0 ≤ l) (ha : Box l p.a) (hb : Box l p.b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    convexHull ℝ (profilePairs g (contract p t s)) ⊆ convexHull ℝ (profilePairs g p) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro z ⟨⟨α,β⟩,rfl⟩
  have C0 := hyBoth g p hl ha hb α β
  have C1 := hyForward g p hl ha α β
  have C2 := hyReverse g p hl hb α β
  have C3 := point_mem g p α β
  have h := mix_mem (convex_convexHull ℝ _)
    (mix_mem (convex_convexHull ℝ _) C0 C1 ht0 ht1)
    (mix_mem (convex_convexHull ℝ _) C2 C3 ht0 ht1) hs0 hs1
  convert h using 1 <;> cases α <;> cases β <;>
    simp [point,prodVal,mix,contract,forward,reverse,rootWeight,response] <;> ring

  all_goals simp

#print axioms contraction_profile_hull_subset
end
end O34
