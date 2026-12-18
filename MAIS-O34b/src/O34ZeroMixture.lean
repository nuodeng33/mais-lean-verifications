import O34FirstOrderOverlap
namespace O34
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I]

def mixDot (u q : I → ℝ) : ℝ := ∑ i, q i*u i

def zeroMixture (v : I → ℝ) : Set (I → ℝ) :=
  stdSimplex ℝ I ∩ {q | mixDot v q = 0}

def zeroSupport (v z : I → ℝ) : ℝ :=
  sSup ((fun q => |mixDot z q|) '' zeroMixture v)

theorem mixDot_continuous (v : I → ℝ) : Continuous (mixDot v) := by
  unfold mixDot
  fun_prop

theorem zeroMixture_compact (v : I → ℝ) : IsCompact (zeroMixture v) :=
  (isCompact_stdSimplex (ι := I)).inter_right
    (isClosed_eq (mixDot_continuous v) continuous_const)

theorem mixDot_line (u q r : I → ℝ) (t : ℝ) :
    mixDot u ((1-t) • q+t • r) = (1-t)*mixDot u q+t*mixDot u r := by
  unfold mixDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mixDot_vertex [DecidableEq I] (u : I → ℝ) (i : I) :
    mixDot u ((Pi.single i (1:ℝ) : I → ℝ)) = u i := by
  simp [mixDot,Pi.single_apply,Finset.sum_ite_eq']

theorem mix_to_vertex_mem [DecidableEq I] {q : I → ℝ}
    (hq : q ∈ stdSimplex ℝ I) (i : I) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t) • q+t • (Pi.single i (1:ℝ) : I → ℝ) ∈ stdSimplex ℝ I :=
  (convex_stdSimplex ℝ I) hq (single_mem_stdSimplex ℝ i) (sub_nonneg.mpr ht1) ht0 (by ring)

theorem zeroMixture_nonempty_of_signs (v : I → ℝ)
    (hplus : ∃ i, 0 < v i) (hminus : ∃ i, v i < 0) : (zeroMixture v).Nonempty := by
  classical
  obtain ⟨i,hi⟩ := hplus
  obtain ⟨j,hj⟩ := hminus
  let t := v i/(v i-v j)
  have hd : 0 < v i-v j := by linarith
  have ht0 : 0 ≤ t := div_nonneg hi.le hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨(1-t) • (Pi.single i (1:ℝ) : I → ℝ)+t • (Pi.single j (1:ℝ) : I → ℝ),
    mix_to_vertex_mem (single_mem_stdSimplex ℝ i) j ht0 ht1,?_⟩
  change mixDot v ((1-t) • (Pi.single i (1:ℝ) : I → ℝ)+t • (Pi.single j (1:ℝ) : I → ℝ)) = 0
  rw [mixDot_line,mixDot_vertex,mixDot_vertex]
  have he : t*(v i-v j) = v i := div_mul_cancel₀ _ hd.ne'
  nlinarith only [he]

theorem zeroSupport_attains (v z : I → ℝ) (hplus : ∃ i, 0 < v i) (hminus : ∃ i, v i < 0) :
    ∃ q ∈ zeroMixture v, |mixDot z q| = zeroSupport v z := by
  obtain ⟨q,hq,H⟩ := (zeroMixture_compact v).exists_isMaxOn
    (zeroMixture_nonempty_of_signs v hplus hminus) (mixDot_continuous z).abs.continuousOn
  unfold zeroSupport
  exact ⟨q,hq,le_antisymm
    (le_csSup ((zeroMixture_compact v).image (mixDot_continuous z).abs).bddAbove ⟨q,hq,rfl⟩)
    (csSup_le ⟨_,q,hq,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact H hr))⟩

/-- A sharper constructive alternative to subsequence localization:
move any crossing mixture to the actual zero slice by adding one
opposite-sign anchor, with a quantitative directional-gap error. -/
theorem zeroMixture_repair [DecidableEq I] (v z q : I → ℝ)
    (hq : q ∈ stdSimplex ℝ I) (i : I)
    (hopp : mixDot v q * v i < 0) (m : ℝ) (hm : 0 < m) (hi : m ≤ |v i|)
    (B : ℝ) (hqB : |mixDot z q| ≤ B) (hiB : |z i| ≤ B) :
    ∃ q₀ ∈ zeroMixture v, |mixDot z q - mixDot z q₀| ≤ 2*B*|mixDot v q|/m := by
  let a := mixDot v q
  let c := v i
  let t := |a|/(|a|+|c|)
  have hc : 0 < |c| := hm.trans_le hi
  have hd := add_pos_of_nonneg_of_pos (abs_nonneg a) hc
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  let q₀ := (1-t) • q+t • (Pi.single i (1:ℝ) : I → ℝ)
  have hz : mixDot v q₀ = 0 := by
    dsimp only [q₀]
    rw [mixDot_line,mixDot_vertex]
    change (1-t)*a+t*c = 0
    have he : t*(|a|+|c|) = |a| := div_mul_cancel₀ _ hd.ne'
    change a*c < 0 at hopp
    rcases mul_neg_iff.mp hopp with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · rw [abs_of_pos ha, abs_of_neg hc] at he
      nlinarith only [he]
    · rw [abs_of_neg ha, abs_of_pos hc] at he
      nlinarith only [he]
  refine ⟨q₀,⟨mix_to_vertex_mem hq i ht0 ht1,hz⟩,?_⟩
  dsimp only [q₀]
  rw [mixDot_line,mixDot_vertex]
  rw [show mixDot z q - ((1-t)*mixDot z q + t*z i) = t*(mixDot z q-z i) by ring,
    abs_mul,abs_of_nonneg ht0]
  have hh : |mixDot z q-z i| ≤ 2*B := by
    calc
      _ ≤ |mixDot z q|+|z i| := abs_sub _ _
      _ ≤ _ := by linarith
  have hB : 0 ≤ 2*B := by linarith [abs_nonneg (z i)]
  calc
    _ ≤ t*(2*B) := mul_le_mul_of_nonneg_left hh ht0
    _ ≤ (|a|/m)*(2*B) := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact div_le_div_of_nonneg_left (abs_nonneg a) hm (by linarith [abs_nonneg a])
    _ = _ := by ring

#print axioms zeroSupport_attains
#print axioms zeroMixture_repair
end
end O34
