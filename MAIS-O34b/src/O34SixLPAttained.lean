import O34ZeroSliceVertices
import O34ReverseMirror

namespace O34
open Set Metric
noncomputable section
local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

private theorem tangent_scale (l a : ℝ) (b : Bool → ℝ) (h : Theta)
    (ht : forwardTangent l a b h) {r : ℝ} (hr : 0≤r) :
    forwardTangent l a b (r • h) := by
  have box (u d : ℝ) (H : tangentBox l u d) : tangentBox l u (r*d) :=
    ⟨fun he => mul_nonneg hr (H.1 he),fun he => mul_nonpos_of_nonneg_of_nonpos hr (H.2 he)⟩
  refine ⟨box _ _ ht.1,box _ _ ht.2.1,box _ _ ht.2.2.1,?_,?_⟩
  · intro hEq
    change 0≤r*h 2-r*h 1
    rw [← mul_sub]
    exact mul_nonneg hr (ht.2.2.2.1 hEq)
  · intro hEq
    change 0≤r*h 1-r*h 2
    rw [← mul_sub]
    exact mul_nonneg hr (ht.2.2.2.2 hEq)

private theorem slope_scale (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (hp : ∃ i, 0<baseV g a b i) (hn : ∃ i, baseV g a b i<0)
    (h : Theta) {r : ℝ} (hr : 0≤r) :
    chartSlope g a b (r • h) = r*chartSlope g a b h := by
  let v := baseV g a b
  let u := forwardJac g a b h
  let w := forwardJac g a b (r • h)
  have hw (i : Prof) : w i = r*u i := by
    simp only [w,u,forwardJac,Pi.smul_apply,smul_eq_mul]
    ring
  have H (q : Prof → ℝ) : |mixDot w q| = r*|mixDot u q| := by
    have he : mixDot w q = r*mixDot u q := by
      simp only [mixDot,hw,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he,abs_mul,abs_of_nonneg hr]
  have he : zeroSupport v w = r*zeroSupport v u := by
    obtain ⟨q,hq,hqe⟩ := zeroSupport_attains v w hp hn
    obtain ⟨p,hp',hpe⟩ := zeroSupport_attains v u hp hn
    exact le_antisymm
      (hqe ▸ (H q).le.trans (mul_le_mul_of_nonneg_left (zeroSupport_upper_at v u q hq) hr))
      (hpe ▸ (H p).ge.trans (zeroSupport_upper_at v w p hp'))
  change zeroSupport v w / 4 = r*(zeroSupport v u/4)
  rw [he]
  ring

def slopeLevel (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ) : Set Theta :=
  {h | sixLPFeasible g l a b h}

private theorem level_norm (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (hp : ∃ i, 0<baseV g a b i) (hn : ∃ i, baseV g a b i<0) {c : ℝ}
    (hc : 0<c)
    (hmin : ∀ h, forwardTangent l a b h → ‖h‖=1 → c≤chartSlope g a b h)
    {h : Theta} (hh : h ∈ slopeLevel g l a b) : ‖h‖≤1/(4*c) := by
  have hf := (six_lp_feasible_exact g l a b hp hn h).1 hh
  by_cases h0 : h=0
  · simp [h0]; positivity
  have hp0 : 0<‖h‖ := norm_pos_iff.mpr h0
  let t := ‖h‖⁻¹
  have ht : 0<t := inv_pos.mpr hp0
  have hnorm : ‖t • h‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact inv_mul_cancel₀ hp0.ne'
  have hbound := hmin (t • h) (tangent_scale l a b h hf.1 ht.le) hnorm
  rw [slope_scale g a b hp hn h ht.le] at hbound
  have he : chartSlope g a b h ≤ 1/4 := by unfold chartSlope; linarith [hf.2]
  apply (le_div_iff₀ (by positivity : 0<4*c)).2
  have hh' := hbound.trans (mul_le_mul_of_nonneg_left he ht.le)
  have H := mul_le_mul_of_nonneg_right hh' hp0.le
  have et : t*‖h‖=1 := inv_mul_cancel₀ hp0.ne'
  calc
    ‖h‖*(4*c) = 4*(c*‖h‖) := by ring
    _ ≤ 4*((t*(1/4))*‖h‖) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = 1 := by rw [show 4*((t*(1/4))*‖h‖)=t*‖h‖ by ring,et]

private theorem compact_six_level (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (hp : ∃ i, 0<baseV g a b i) (hn : ∃ i, baseV g a b i<0) {c : ℝ}
    (hc : 0<c)
    (hmin : ∀ h, forwardTangent l a b h → ‖h‖=1 → c≤chartSlope g a b h) :
    IsCompact (slopeLevel g l a b) := by
  have he : slopeLevel g l a b = {h | forwardTangent l a b h} ∩
      {h | zeroSupport (baseV g a b) (forwardJac g a b h)≤1} := by
    ext h
    exact six_lp_feasible_exact g l a b hp hn h
  have hj : Continuous (forwardJac g a b) := by
    apply continuous_pi
    intro i
    unfold forwardJac
    fun_prop
  have hclosed : IsClosed (slopeLevel g l a b) := by
    rw [he]
    exact (forwardTangent_closed l a b).inter
      (isClosed_le ((zeroSupport_continuous (baseV g a b) hp hn).comp hj) continuous_const)
  apply (isCompact_closedBall (0:Theta) (1/(4*c))).of_isClosed_subset hclosed
  intro h hh
  simpa [dist_eq_norm] using level_norm g l a b hp hn hc hmin hh

/-- The literal constraints indexed by all extreme points equal the finite
LP constraints (not just a bound on the optimal value). -/
theorem exact_vertex_lp_slice (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (h : Theta) :
    sixLPFeasible g l a b h ↔ forwardTangent l a b h ∧
      ∀ q ∈ (zeroMixture (baseV g a b)).extremePoints ℝ,
        |mixDot (forwardJac g a b h) q|≤1 := by
  classical
  unfold sixLPFeasible
  apply and_congr_right
  intro _
  constructor
  · intro H q hq
    rcases (zero_mixture_extreme_iff _ _).1 hq with ⟨i,hi,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
    · simpa [coordinateAtom,mixDot_vertex] using H.1 i hi
    · rw [crossing_atom_dot _ _ _ _ hi hj]
      exact H.2 i j hi hj
  · intro H
    constructor
    · intro i hi
      have he := H (coordinateAtom i) ((zero_mixture_extreme_iff _ _).2 (Or.inl ⟨i,hi,rfl⟩))
      simpa [coordinateAtom,mixDot_vertex] using he
    · intro i j hi hj
      have he := H (crossingAtom (baseV g a b) i j)
        ((zero_mixture_extreme_iff _ _).2 (Or.inr ⟨i,j,hi,hj,rfl⟩))
      rwa [crossing_atom_dot _ _ _ _ hi hj] at he

def signedLPValue (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (k : Fin 3) (s : Bool) : ℝ :=
  sSup (signedCoordinateObjective k s '' slopeLevel g l a b)

def maxLP (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3 × Bool)).Nonempty)
    (fun p => signedLPValue g l a b p.1 p.2)

/-- All six programs attain their own values; their maximum is the
level-one tangent sup norm, and its fourfold multiple is the radius coefficient. -/
theorem original_six_attained_lp_values (g : Bool → Bool → ℝ) (l a : ℝ) (b : Bool → ℝ)
    (hp : ∃ i, 0<baseV g a b i) (hn : ∃ i, baseV g a b i<0) (u : Theta)
    (hu : forwardTangent l a b u) (hunit : ‖u‖=1) (hc : 0<chartSlope g a b u)
    (hmin : ∀ h, forwardTangent l a b h → ‖h‖=1 → chartSlope g a b u ≤ chartSlope g a b h) :
    (∀ k s, ∃ h, sixLPFeasible g l a b h ∧
      signedCoordinateObjective k s h=signedLPValue g l a b k s ∧
      ∀ y, sixLPFeasible g l a b y → signedCoordinateObjective k s y ≤ signedCoordinateObjective k s h) ∧
    (∃ k s, signedLPValue g l a b k s=maxLP g l a b) ∧
    (maxLP g l a b = sSup (norm '' slopeLevel g l a b)) ∧
    4*maxLP g l a b=1/chartSlope g a b u := by
  let c := chartSlope g a b u
  let R := 1/(4*c)
  have hR : 0<R := by dsimp [R]; positivity
  let w := R • u
  have hwF : w ∈ slopeLevel g l a b := by
    apply (six_lp_feasible_exact g l a b hp hn w).2
    refine ⟨tangent_scale l a b u hu hR.le,?_⟩
    have h : chartSlope g a b w=R*c := slope_scale g a b hp hn u hR.le
    have h' : R*c=1/4 := by dsimp [R]; field_simp; exact div_self hc.ne'
    unfold chartSlope at h
    linarith
  have hwN : ‖w‖=R := by rw [show w=R • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hunit,mul_one]
  have hcompact := compact_six_level g l a b hp hn hc hmin
  have attained (k s) : ∃ h, sixLPFeasible g l a b h ∧
      signedCoordinateObjective k s h=signedLPValue g l a b k s ∧
      ∀ y, sixLPFeasible g l a b y → signedCoordinateObjective k s y ≤ signedCoordinateObjective k s h := by
    have hcont : Continuous (signedCoordinateObjective k s) := by
      cases s
      · change Continuous (fun y : Theta => -y k)
        exact (continuous_apply k).neg
      · change Continuous (fun y : Theta => y k)
        exact continuous_apply k
    obtain ⟨h,hh,H⟩ := hcompact.exists_isMaxOn ⟨w,hwF⟩ hcont.continuousOn
    refine ⟨h,hh,le_antisymm ?_ ?_,fun y hy => H hy⟩
    · exact le_csSup (hcompact.image hcont).bddAbove ⟨h,hh,rfl⟩
    · exact csSup_le ⟨_,h,hh,rfl⟩ (by rintro _ ⟨y,hy,rfl⟩; exact H hy)
  obtain ⟨⟨k,s⟩,_,hks⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin 3 × Bool))) Finset.univ_nonempty
      (fun p => signedLPValue g l a b p.1 p.2)
  have hks' : signedLPValue g l a b k s=maxLP g l a b := hks.symm
  have hval (k : Fin 3) (s : Bool) : signedLPValue g l a b k s ≤ maxLP g l a b :=
    Finset.le_sup' (fun p : Fin 3 × Bool => signedLPValue g l a b p.1 p.2) (Finset.mem_univ (k,s))
  obtain ⟨h,hh,he,_⟩ := attained k s
  have hupper : maxLP g l a b≤R := by
    rw [← hks',← he]
    have hb : |h k|≤‖h‖ := by simpa [← Real.norm_eq_abs] using norm_le_pi_norm h k
    have hv : signedCoordinateObjective k s h≤|h k| := by
      cases s
      · exact neg_le_abs _
      · exact le_abs_self _
    exact hv.trans (hb.trans (level_norm g l a b hp hn hc hmin hh))
  have hb0 : 0≤maxLP g l a b := by
    have hacc (s : Bool) : signedCoordinateObjective 0 s w≤maxLP g l a b := by
      obtain ⟨y,_,hy,hmax⟩ := attained 0 s
      exact (hmax w hwF).trans (hy.trans_le (hval 0 s))
    have h1 := hacc true
    have h2 := hacc false
    simp [signedCoordinateObjective] at h1 h2
    linarith
  have lwb : R≤maxLP g l a b := by
    rw [← hwN]
    apply (six_lp_common_upper_exact g l a (maxLP g l a b) b hb0 hp hn).2
    · intro i j y hy
      obtain ⟨z,_,hz,hmax⟩ := attained i j
      exact (hmax y hy).trans (hz.trans_le (hval i j))
    · exact ((six_lp_feasible_exact g l a b hp hn w).1 hwF).1
    · exact ((six_lp_feasible_exact g l a b hp hn w).1 hwF).2
  have hm : maxLP g l a b=R := hupper.antisymm lwb
  refine ⟨attained,⟨k,s,hks'⟩,?_,?_⟩
  · rw [hm]
    exact (le_csSup (hcompact.image continuous_norm).bddAbove ⟨w,hwF,hwN⟩).antisymm
      (csSup_le ⟨_,w,hwF,rfl⟩ (by rintro _ ⟨z,hz,rfl⟩; exact level_norm g l a b hp hn hc hmin hz))
  · rw [hm]
    dsimp [R,c]
    field_simp [hc.ne']

#print axioms exact_vertex_lp_slice
#print axioms original_six_attained_lp_values
end
end O34
