import O34FirstOrderBounds
namespace O34
noncomputable section
open Set
variable {I : Type*} [Fintype I]

theorem diagonal_gauge_uniform_lower
    (v z : I → ℝ) (ε : ℝ)
    {m B : ℝ} (hm : 0 < m) (hp : ∃ i, m ≤ v i) (hn : ∃ i, v i ≤ -m)
    (hB : ∀ i, |z i| ≤ B) (hsmall : 2* |ε| * B ≤ m) :
    |ε|/4*zeroSupport v z - |ε|^2*B^2/(4*m) ≤
      finitePairGauge v (fun i => v i+ε*z i) := by
  classical
  have hplus : ∃ i, 0 < v i := by obtain ⟨i,h⟩ := hp; exact ⟨i,hm.trans_le h⟩
  have hminus : ∃ i, v i < 0 := by obtain ⟨i,h⟩ := hn; exact ⟨i,by linarith⟩
  have hS := zeroSupport_bounds v z hplus hminus hB
  have hB0 := hS.1.trans hS.2
  let L := zeroSupport v z
  let E := |ε|
  let cost := finitePairGauge v (fun i => v i+ε*z i)
  have hge (q : I → ℝ) (hq : q ∈ stdSimplex ℝ I) : overlap (diagPoint v z ε q) ≤ cost := by
    unfold cost finitePairGauge
    rw [← exact_diag_hull]
    have hmem : overlap (diagPoint v z ε q) ∈ overlap '' (diagPoint v z ε '' stdSimplex ℝ I) := ⟨_,⟨q,hq,rfl⟩,rfl⟩
    apply le_csSup _ hmem
    refine ⟨E/4*(L+2*B^2*E/m),?_⟩
    rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
    exact diag_overlap_uniform_upper v z r ε hr hm hp hn hB
  obtain ⟨q,hq,hL⟩ := zeroSupport_attains v z hplus hminus
  have hcost0 : 0 ≤ cost := by
    apply le_trans _ (hge q hq.1)
    unfold overlap
    split
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  change E/4*L-E^2*B^2/(4*m) ≤ cost
  have herr0 : 0 ≤ E^2*B^2/(4*m) := by positivity
  by_cases hzero : E*L = 0
  · rw [show E/4*L = 0 by linarith only [hzero]]
    linarith
  let b := mixDot z q
  have hb : |b| = L := hL
  have hab : |ε*b| = E*L := by rw [abs_mul,hb]
  have hne : ε*b ≠ 0 := by
    intro h
    rw [h,abs_zero] at hab
    exact hzero hab.symm
  obtain ⟨i,hi,hmi⟩ : ∃ i, v i*(ε*b) < 0 ∧ m ≤ |v i| := by
    rcases hne.lt_or_gt with hneg | hpos
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i,mul_neg_of_pos_of_neg (hm.trans_le hi) hneg,hi.trans (le_abs_self _)⟩
    · obtain ⟨i,hi⟩ := hn
      refine ⟨i,mul_neg_of_neg_of_pos (by linarith) hpos,?_⟩
      rw [abs_of_nonpos (by linarith : v i ≤ 0)]
      linarith
  let a := v i
  let c := z i
  have hbB : |b| ≤ B := hb.trans_le hS.2
  have hdif : |c-b| ≤ 2*B := (abs_sub _ _).trans (by linarith [hB i])
  have hshift : |ε*(c-b)| ≤ 2*E*B := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hdif (abs_nonneg ε)
    dsimp [E]
    nlinarith only [hmul]
  have hmass : |ε*b| ≤ |a| := by
    rw [hab]
    have ht := mul_le_mul_of_nonneg_left hS.2 (abs_nonneg ε)
    have hnn := mul_nonneg (abs_nonneg ε) hB0
    exact le_trans (show E*L ≤ m by dsimp [E,L]; nlinarith only [ht,hsmall,hnn]) hmi
  obtain ⟨t,ht,_,he⟩ := balancing_anchor_exact a b c ε hi (hshift.trans (hsmall.trans hmi)) hmass
  let r := (1-t) • q+t • (Pi.single i (1:ℝ) : I → ℝ)
  have hr := mix_to_vertex_mem hq.1 i ht.1 ht.2
  have hv : mixDot v q = 0 := hq.2
  have hpoint : diagPoint v z ε r = (t*a,(1-t)*(ε*b)+t*(a+ε*c)) := by
    simp only [diagPoint,r,mixDot_line,mixDot_vertex,hv, mul_zero,zero_add]
    dsimp [a,b,c]
    congr 1 <;> ring
  have hupperD := hge r hr
  rw [hpoint,he,hab] at hupperD
  let D := |2*a+ε*(c-b)|
  have hD : |a| ≤ D := by
    have ht := abs_add_le (2*a+ε*(c-b)) (-(ε*(c-b)))
    rw [show 2*a+ε*(c-b)+ -(ε*(c-b)) = 2*a by ring,abs_neg,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
    dsimp [D]
    linarith
  have hDpos : 0 < D := hm.trans_le (hmi.trans hD)
  have hDupper : D ≤ 2* |a|+2*E*B := by
    have hh := abs_add_le (2*a) (ε*(c-b))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    dsimp [D]
    linarith
  have hrat : E*L/(4*(1+E*B/m)) ≤ E*L* |a|/(2*D) := by
    have h₁ : 0 < 4*(1+E*B/m) := by positivity
    have h₂ : 0 < 2*D := by positivity
    apply (div_le_div_iff₀ h₁ h₂).2
    have hmi' : E*B ≤ |a| *(E*B/m) := by
      calc
        _ = (E*B/m)*m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ (E*B/m)* |a| := mul_le_mul_of_nonneg_left hmi (by positivity)
        _ = _ := by ring
    have hh : 2*D ≤ |a| *(4*(1+E*B/m)) := by nlinarith only [hDupper,hmi']
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (abs_nonneg ε) hS.1)]
  have hsmallRat : E/4*L-E^2*B^2/(4*m) ≤ E*L/(4*(1+E*B/m)) := by
    let r := E*B/m
    have hr0 : 0 ≤ r := by positivity
    have hpos : 0 < 4*(1+r) := by positivity
    have hcomp : E*L*r/4 ≤ E^2*B^2/(4*m) := by
      have H := mul_le_mul_of_nonneg_left hS.2 (by positivity : 0 ≤ E^2*B)
      dsimp [r,L]
      calc
        _ = (E^2*B*zeroSupport v z)/(4*m) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [H]) (by positivity)
    apply le_trans (sub_le_sub_left hcomp _)
    change E/4*L-E*L*r/4 ≤ E*L/(4*(1+r))
    apply (le_div_iff₀ hpos).2
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg ε) hS.1) (sq_nonneg r)]
  exact hsmallRat.trans (hrat.trans hupperD)

#print axioms diagonal_gauge_uniform_lower
end
end O34
