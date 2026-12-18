import O34ZeroSliceFinite
import Mathlib.Analysis.Convex.Extreme

namespace O34
open Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateAtom (i : I) : I → ℝ := Pi.single i 1

def crossingAtom (v : I → ℝ) (i j : I) : I → ℝ :=
  ((-v j)/(v i-v j)) • coordinateAtom i + (v i/(v i-v j)) • coordinateAtom j

def IsTieAtom (v q : I → ℝ) : Prop :=
  (∃ i, v i=0 ∧ q=coordinateAtom i) ∨
  ∃ i j, 0<v i ∧ v j<0 ∧ q=crossingAtom v i j

private theorem coord_in_slice (v : I → ℝ) (i : I) (h : v i=0) :
    coordinateAtom i ∈ zeroMixture v :=
  ⟨single_mem_stdSimplex ℝ i,(mixDot_vertex v i).trans h⟩

omit [Fintype I] [DecidableEq I] in
private theorem crossing_mass (v : I → ℝ) (i j : I) (hi : 0<v i) (hj : v j<0) :
    (-v j)/(v i-v j) + v i/(v i-v j) = 1 := by
  rw [← add_div,show -v j+v i=v i-v j by ring,div_self (by linarith : v i-v j ≠ 0)]

theorem crossing_atom_dot (v z : I → ℝ) (i j : I) (hi : 0<v i) (hj : v j<0) :
    mixDot z (crossingAtom v i j) = tieValue v z i j := by
  let t := v i/(v i-v j)
  have hm : (-v j)/(v i-v j) = 1-t := by have := crossing_mass v i j hi hj; linarith
  unfold crossingAtom
  rw [hm]
  change mixDot z ((1-t) • (Pi.single i 1 : I → ℝ)+t • (Pi.single j 1 : I → ℝ)) = _
  rw [mixDot_line,mixDot_vertex,mixDot_vertex]
  simp only [tieValue,t]
  field_simp [show v i-v j ≠ 0 by linarith]
  ring

private theorem crossing_in_slice (v : I → ℝ) (i j : I) (hi : 0<v i) (hj : v j<0) :
    crossingAtom v i j ∈ zeroMixture v := by
  have hd : 0<v i-v j := by linarith
  refine ⟨(convex_stdSimplex ℝ I) (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
    (div_nonneg (neg_nonneg.mpr hj.le) hd.le) (div_nonneg hi.le hd.le) (crossing_mass v i j hi hj),?_⟩
  change mixDot v (crossingAtom v i j) = 0
  rw [crossing_atom_dot v v i j hi hj]
  unfold tieValue
  have h : -v j*v i+v i*v j=0 := by ring
  rw [h,zero_div]

private theorem atom_under_some_support (v q : I → ℝ) (hq : q ∈ zeroMixture v) :
    ∃ c, IsTieAtom v c ∧ c ∈ zeroMixture v ∧ ∀ i, 0<c i → 0<q i := by
  by_cases hz : ∃ i, 0<q i ∧ v i=0
  · obtain ⟨i,hi,hv⟩ := hz
    refine ⟨coordinateAtom i, Or.inl ⟨i,hv,rfl⟩,coord_in_slice v i hv,?_⟩
    intro j hj
    by_cases h : j=i
    · rwa [h]
    · simp [coordinateAtom,h] at hj
  · have hnz : ∀ i, 0<q i → v i≠0 := fun i h he => hz ⟨i,h,he⟩
    have hmass : ∃ i, 0<q i := by
      by_contra! hh
      have he : q = 0 := funext fun i => le_antisymm (hh i) (hq.1.1 i)
      have hs := hq.1.2
      simp [he] at hs
    obtain ⟨k,hk⟩ := hmass
    have htie : mixDot v q = 0 := hq.2
    have hp : ∃ i, 0<q i ∧ 0<v i := by
      by_contra! H
      have hn (i : I) : q i*v i ≤ 0 := by
        rcases (hq.1.1 i).eq_or_lt with h | h
        · rw [← h,zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos h.le (H i h)
      have hvk : v k<0 := lt_of_le_of_ne (H k hk) (hnz k hk)
      have he : ∑ i, -(q i*v i) > 0 :=
        Finset.sum_pos' (fun i _ => neg_nonneg.mpr (hn i))
          ⟨k,Finset.mem_univ _,neg_pos.mpr (mul_neg_of_pos_of_neg hk hvk)⟩
      rw [Finset.sum_neg_distrib,← mixDot,htie,neg_zero] at he
      exact (lt_irrefl 0) he
    have hn : ∃ i, 0<q i ∧ v i<0 := by
      by_contra! H
      have hp' (i : I) : 0≤q i*v i := by
        rcases (hq.1.1 i).eq_or_lt with h | h
        · rw [← h,zero_mul]
        · exact mul_nonneg h.le (H i h)
      have hvk : 0<v k := lt_of_le_of_ne (H k hk) (Ne.symm (hnz k hk))
      have he : 0 < ∑ i, q i*v i :=
        Finset.sum_pos' (fun i _ => hp' i) ⟨k,Finset.mem_univ _,mul_pos hk hvk⟩
      rw [← mixDot,htie] at he
      exact (lt_irrefl 0) he
    obtain ⟨i,hi,hvi⟩ := hp
    obtain ⟨j,hj,hvj⟩ := hn
    refine ⟨crossingAtom v i j,Or.inr ⟨i,j,hvi,hvj,rfl⟩,crossing_in_slice v i j hvi hvj,?_⟩
    intro r hr
    by_cases hri : r=i
    · rwa [hri]
    by_cases hrj : r=j
    · rwa [hrj]
    simp [crossingAtom,coordinateAtom,hri,hrj] at hr

private theorem extreme_eq_supported_candidate (v q c : I → ℝ)
    (hq : q ∈ (zeroMixture v).extremePoints ℝ) (hc : c ∈ zeroMixture v)
    (hs : ∀ i, 0<c i → 0<q i) : c=q := by
  classical
  have hqS := (mem_extremePoints_iff_left.mp hq).1
  let b : I → ℝ := fun i => if 0<c i then q i/c i else 1
  let S := insert (1:ℝ) (Finset.univ.image b)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hb (i : I) : 0 < b i := by
    unfold b
    split
    · exact div_pos (hs i ‹_›) ‹_›
    · norm_num
  let e := S.min' hS / 2
  have hmin : 0 < S.min' hS := by
    have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
      exact he ▸ hb i
  have he : 0<e := half_pos hmin
  have he1 : e<1 := by
    have H := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
    dsimp [e]; linarith
  have hdom (i : I) : e*c i ≤ q i := by
    by_cases hi : 0<c i
    · have hbmem : b i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ i))
      have hbound := Finset.min'_le S (b i) hbmem
      have hh : e ≤ q i/c i := by
        dsimp [e]
        simp only [b,hi,if_true] at hbound
        linarith
      exact (le_div_iff₀ hi).1 hh
    · have hzero := le_antisymm (le_of_not_gt hi) (hc.1.1 i)
      rw [hzero,mul_zero]
      exact hqS.1.1 i
  let d : I → ℝ := fun i => (q i-e*c i)/(1-e)
  have hd0 : 0<1-e := sub_pos.mpr he1
  have hd (i : I) : q i = e*c i+(1-e)*d i := by
    dsimp [d]
    field_simp [hd0.ne']
    ring
  have hdS : d ∈ zeroMixture v := by
    refine ⟨⟨fun i => div_nonneg (sub_nonneg.mpr (hdom i)) hd0.le,?_⟩,?_⟩
    · change ∑ i,(q i-e*c i)/(1-e)=1
      simp only [div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hqS.1.2,hc.1.2,mul_one,mul_inv_cancel₀ hd0.ne']
    · change mixDot v d=0
      have hqeq : q=(1-(1-e)) • c+(1-e) • d := by
        funext i; change q i = (1-(1-e))*c i+(1-e)*d i
        convert hd i using 1 <;> ring
      have hz : mixDot v q=0 := hqS.2
      rw [hqeq,mixDot_line,show mixDot v c=0 from hc.2,mul_zero,zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hd0.ne'
  apply (mem_extremePoints_iff_left.mp hq).2 c hc d hdS
  refine ⟨e,1-e,he,hd0,by ring,?_⟩
  funext i
  exact (hd i).symm

omit [DecidableEq I] in
private theorem endpoint_supported (q x y : I → ℝ) (a b : ℝ)
    (hx : x ∈ stdSimplex ℝ I) (hy : y ∈ stdSimplex ℝ I)
    (ha : 0<a) (hb : 0<b) (he : a • x+b • y=q)
    (i : I) (hz : q i=0) : x i=0 := by
  have H : a*x i+b*y i=0 := (congrFun he i).trans hz
  have H0 := mul_nonneg ha.le (hx.1 i)
  have H1 := mul_nonneg hb.le (hy.1 i)
  have h : a*x i=0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left ha.ne'

private theorem slice_supported_pair_unique (v x y : I → ℝ) (i j : I) (hn : i≠j)
    (hvi : v i ≠ v j) (hx : x ∈ zeroMixture v) (hy : y ∈ zeroMixture v)
    (hx0 : ∀ k, k≠i → k≠j → x k=0) (hy0 : ∀ k, k≠i → k≠j → y k=0) : x=y := by
  have equations (q : I → ℝ) (hq : q ∈ zeroMixture v) (hq0 : ∀ k, k≠i → k≠j → q k=0) :
      q i+q j=1 ∧ q i*v i+q j*v j=0 := by
    have hpoly (f : I → ℝ) (hf : ∀ k, k≠i → k≠j → f k=0) :
        ∑ k, f k = f i+f j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I))
        (fun k _ hk => hf k (fun he => hk (by simp [he])) (fun he => hk (by simp [he])))]
      simp [hn]
    constructor
    · rw [← hpoly q hq0]; exact hq.1.2
    · rw [← hpoly (fun k => q k*v k) (fun k hi hj => by simp [hq0 k hi hj])]
      exact hq.2
  obtain ⟨hxm,hxv⟩ := equations x hx hx0
  obtain ⟨hym,hyv⟩ := equations y hy hy0
  have hh : (x i-y i)*(v i-v j)=0 := by nlinarith only [hxv,hyv,congrArg (fun t => t*v j) hxm,congrArg (fun t => t*v j) hym]
  have hi : x i=y i := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hvi))
  have hj : x j=y j := by linarith
  funext k
  by_cases hki : k=i
  · rwa [hki]
  by_cases hkj : k=j
  · rwa [hkj]
  rw [hx0 k hki hkj,hy0 k hki hkj]

private theorem slice_supported_single_unique (v x : I → ℝ) (i : I)
    (hx : x ∈ zeroMixture v) (hx0 : ∀ k, k≠i → x k=0) : x=coordinateAtom i := by
  have hi : x i=1 := by
    rw [← hx.1.2,Finset.sum_eq_single i (fun j _ hj => hx0 j hj) (by simp)]
  funext k
  by_cases h : k=i
  · subst k; simpa [coordinateAtom] using hi
  · simp [coordinateAtom,h,hx0 k h]

/-- Original Lemma 7.1 with pointwise extreme-point iff. Distinct
indices with equal profile values are not identified. -/
theorem zero_mixture_extreme_iff (v q : I → ℝ) :
    q ∈ (zeroMixture v).extremePoints ℝ ↔ IsTieAtom v q := by
  constructor
  · intro hq
    obtain ⟨c,hc,hcS,hs⟩ := atom_under_some_support v q (extremePoints_subset hq)
    rwa [extreme_eq_supported_candidate v q c hq hcS hs] at hc
  · intro hq
    apply mem_extremePoints_iff_left.mpr
    rcases hq with ⟨i,hi,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
    · refine ⟨coord_in_slice v i hi,?_⟩
      rintro x hx y hy ⟨a,b,ha,hb,_,he⟩
      exact slice_supported_single_unique v x i hx (fun k hk =>
        endpoint_supported _ _ _ _ _ hx.1 hy.1 ha hb he k (by simp [coordinateAtom,hk]))
    · have hS := crossing_in_slice v i j hi hj
      refine ⟨hS,?_⟩
      rintro x hx y hy ⟨a,b,ha,hb,_,he⟩
      have h0 (k : I) (hki : k≠i) (hkj : k≠j) : crossingAtom v i j k=0 := by
        simp [crossingAtom,coordinateAtom,hki,hkj]
      have hne : v i≠v j := by linarith
      exact slice_supported_pair_unique v x (crossingAtom v i j) i j
        (fun h => hne (congrArg v h)) hne hx hS
        (fun k hk hj => endpoint_supported _ _ _ _ _ hx.1 hy.1 ha hb he k (h0 k hk hj)) h0

/-- The zero-slice support value is an actual maximum at a listed vertex,
not just the supremum over all feasible mixtures. -/
theorem zeroSupport_max_at_extreme (v z : I → ℝ) (hp : ∃ i, 0<v i) (hn : ∃ i, v i<0) :
    ∃ q ∈ (zeroMixture v).extremePoints ℝ, |mixDot z q| = zeroSupport v z ∧
      ∀ r ∈ (zeroMixture v).extremePoints ℝ, |mixDot z r|≤|mixDot z q| := by
  let S := (zeroMixture v).extremePoints ℝ
  have hf : S.Finite := by
    apply ((Set.finite_range (coordinateAtom (I := I))).union
      (Set.finite_range (fun ij : I × I => crossingAtom v ij.1 ij.2))).subset
    intro q hq
    rcases (zero_mixture_extreme_iff v q).1 hq with ⟨i,_,rfl⟩ | ⟨i,j,_,_,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨(i,j),rfl⟩
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hS : S.Nonempty := ⟨crossingAtom v i j,(zero_mixture_extreme_iff _ _).2
    (Or.inr ⟨i,j,hi,hj,rfl⟩)⟩
  obtain ⟨q,hq,H⟩ := hf.isCompact.exists_isMaxOn hS (mixDot_continuous z).abs.continuousOn
  have hupper := zeroSupport_upper_at v z q (extremePoints_subset hq)
  refine ⟨q,hq,hupper.antisymm ?_,fun r hr => H hr⟩
  apply (zeroSupport_le_iff_exact_tie_tests v z |mixDot z q| ⟨i,hi⟩ ⟨j,hj⟩).2
  constructor
  · intro k hk
    have he := H ((zero_mixture_extreme_iff _ _).2 (Or.inl ⟨k,hk,rfl⟩))
    change |mixDot z (coordinateAtom k)| ≤ |mixDot z q| at he
    simpa [coordinateAtom,mixDot_vertex] using he
  · intro a b ha hb
    have he := H ((zero_mixture_extreme_iff _ _).2 (Or.inr ⟨a,b,ha,hb,rfl⟩))
    change |mixDot z (crossingAtom v a b)| ≤ |mixDot z q| at he
    rwa [crossing_atom_dot _ _ _ _ ha hb] at he

#print axioms crossing_atom_dot
#print axioms zero_mixture_extreme_iff
#print axioms zeroSupport_max_at_extreme
end
end O34
