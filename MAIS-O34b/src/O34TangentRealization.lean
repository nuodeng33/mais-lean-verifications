import O34ForwardTaylor
namespace O34
noncomputable section

def ForwardFeasible (l a : ℝ) (b : Bool → ℝ) : Prop :=
  Box l a ∧ Box l (b false) ∧ Box l (b true) ∧ l ≤ |b true-b false|

def stepChild (b : Bool → ℝ) (d : ℝ) (h : Fin 3 → ℝ) (x : Bool) : ℝ :=
  b x+d*(if x then h 2 else h 1)

private theorem ray_upper {x L u : ℝ} (hx : x ≤ L) (h : x = L → u ≤ 0) :
    ∃ e > 0, ∀ d, 0 ≤ d → d < e → x+d*u ≤ L := by
  rcases hx.eq_or_lt with he | he
  · exact ⟨1,zero_lt_one,fun d hd _ => by
      have hh := mul_nonpos_of_nonneg_of_nonpos hd (h he)
      linarith⟩
  · have hD : 0 < |u|+1 := by positivity
    refine ⟨(L-x)/(|u|+1),div_pos (sub_pos.mpr he) hD,?_⟩
    intro d hd hsmall
    have hs := (lt_div_iff₀ hD).mp hsmall
    have hu := mul_le_mul_of_nonneg_left (le_abs_self u) hd
    nlinarith only [hs,hu,hd]

private theorem ray_lower {x L u : ℝ} (hx : L ≤ x) (h : x = L → 0 ≤ u) :
    ∃ e > 0, ∀ d, 0 ≤ d → d < e → L ≤ x+d*u := by
  obtain ⟨e,he,H⟩ := ray_upper (x:=-x) (L:=-L) (u:=-u) (by linarith)
    (fun hh => by have h' := h (by linarith); linarith)
  refine ⟨e,he,?_⟩
  intro d hd hde
  have hh := H d hd hde
  linarith

private theorem ray_box {l x u : ℝ} (hx : Box l x) (h : tangentBox l x u) :
    ∃ e > 0, ∀ d, 0 ≤ d → d < e → Box l (x+d*u) := by
  obtain ⟨e,he,H⟩ := ray_lower hx.1 h.1
  obtain ⟨f,hf,F⟩ := ray_upper hx.2 h.2
  exact ⟨min e f,lt_min he hf,fun d hd hdf =>
    ⟨H d hd (hdf.trans_le (min_le_left _ _)),F d hd (hdf.trans_le (min_le_right _ _))⟩⟩

theorem forward_tangent_realized_ray {l a : ℝ} {b : Bool → ℝ} {h : Fin 3 → ℝ}
    (hbase : ForwardFeasible l a b) (hh : forwardTangent l a b h) :
    ∃ e > 0, ∀ d, 0 ≤ d → d < e → ForwardFeasible l (a+d*h 0) (stepChild b d h) := by
  obtain ⟨ea,hea,Ha⟩ := ray_box hbase.1 hh.1
  obtain ⟨eb,heb,Hb⟩ := ray_box hbase.2.1 hh.2.1
  obtain ⟨ec,hec,Hc⟩ := ray_box hbase.2.2.1 hh.2.2.1
  have hEdge : ∃ e > 0, ∀ d, 0 ≤ d → d < e →
      l ≤ |stepChild b d h true-stepChild b d h false| := by
    have hb := hbase.2.2.2
    by_cases s : 0 ≤ b true-b false
    · rw [abs_of_nonneg s] at hb
      obtain ⟨e,he,H⟩ := ray_lower hb hh.2.2.2.1
      refine ⟨e,he,fun d hd hde => ?_⟩
      have hu := H d hd hde
      exact (show l ≤ stepChild b d h true-stepChild b d h false by
        simp [stepChild]; linarith).trans (le_abs_self _)
    · rw [abs_of_neg (lt_of_not_ge s)] at hb
      have hRev : l ≤ b false-b true := by linarith
      obtain ⟨e,he,H⟩ := ray_lower hRev hh.2.2.2.2
      refine ⟨e,he,fun d hd hde => ?_⟩
      have hu := H d hd hde
      have hv : l ≤ -(stepChild b d h true-stepChild b d h false) := by simp [stepChild]; linarith
      exact hv.trans (neg_le_abs _)
  obtain ⟨ed,hed,Hd⟩ := hEdge
  refine ⟨min ea (min eb (min ec ed)),lt_min hea (lt_min heb (lt_min hec hed)),?_⟩
  intro d hd hde
  have h1 := hde.trans_le (min_le_left _ _)
  have h2 := hde.trans_le (min_le_right _ _)
  have h3 := h2.trans_le (min_le_right _ _)
  exact ⟨Ha d hd h1, Hb d hd (h2.trans_le (min_le_left _ _)),
    Hc d hd (h3.trans_le (min_le_left _ _)), Hd d hd (h3.trans_le (min_le_right _ _))⟩

/-- Same active branch at a positive displacement yields all original cone
inequalities; this is the finite displacement form used under limits. -/
theorem tangent_of_signed_feasible_step {l a d : ℝ} {b : Bool → ℝ} {h : Fin 3 → ℝ}
    (hd : 0 < d) (hs : ForwardFeasible l (a+d*h 0) (stepChild b d h))
    (h₁ : b true-b false = l → l ≤ stepChild b d h true-stepChild b d h false)
    (h₂ : b false-b true = l → l ≤ stepChild b d h false-stepChild b d h true) :
    forwardTangent l a b h := by
  have coneBox (x u : ℝ) (hx : Box l (x+d*u)) : tangentBox l x u := by
    constructor <;> intro he
    · have hp : 0 ≤ d*u := by linarith [hx.1]
      exact nonneg_of_mul_nonneg_right hp hd
    · have hp : d*u ≤ 0 := by linarith [hx.2]
      exact nonpos_of_mul_nonpos_right hp hd
  refine ⟨coneBox a (h 0) hs.1,coneBox (b false) (h 1) hs.2.1,
    coneBox (b true) (h 2) hs.2.2.1,?_,?_⟩
  · intro he
    have hp := h₁ he
    simp [stepChild] at hp
    have hh : 0 ≤ d*(h 2-h 1) := by linarith
    exact nonneg_of_mul_nonneg_right hh hd
  · intro he
    have hp := h₂ he
    simp [stepChild] at hp
    have hh : 0 ≤ d*(h 1-h 2) := by linarith
    exact nonneg_of_mul_nonneg_right hh hd

theorem tangent_of_local_feasible_step {l a d : ℝ} {b : Bool → ℝ} {h : Fin 3 → ℝ}
    (hl : 0 < l) (hd : 0 < d) (hs : ForwardFeasible l (a+d*h 0) (stepChild b d h))
    (hclose : |d*(h 2-h 1)| < 2*l) :
    forwardTangent l a b h := by
  apply tangent_of_signed_feasible_step hd hs
  · intro he
    have hh : l ≤ |stepChild b d h true-stepChild b d h false| := hs.2.2.2
    by_contra! H
    have hp : stepChild b d h true-stepChild b d h false < 0 := by
      by_contra! H0
      rw [abs_of_nonneg H0] at hh
      linarith
    rw [abs_of_neg hp] at hh
    have hB := (abs_lt.mp hclose).1
    simp [stepChild] at hh
    linarith
  · intro he
    have hh : l ≤ |stepChild b d h true-stepChild b d h false| := hs.2.2.2
    by_contra! H
    have hp : 0 ≤ stepChild b d h true-stepChild b d h false := by
      by_contra! H0
      rw [abs_of_neg H0] at hh
      linarith
    rw [abs_of_nonneg hp] at hh
    have hB := (abs_lt.mp hclose).2
    simp [stepChild] at hh
    linarith

#print axioms forward_tangent_realized_ray
#print axioms tangent_of_local_feasible_step
end
end O34
