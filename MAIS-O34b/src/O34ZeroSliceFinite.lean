import O34FirstOrderSequence
namespace O34
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I]

def tieValue (v z : I → ℝ) (i j : I) : ℝ :=
  ((-v j)*z i+v i*z j)/(v i-v j)

private theorem tie_pair_witness [DecidableEq I] (v z : I → ℝ) (i j : I)
    (hi : 0 < v i) (hj : v j < 0) :
    ∃ q ∈ zeroMixture v, mixDot z q = tieValue v z i j := by
  let t := v i/(v i-v j)
  have hd : 0 < v i-v j := by linarith
  have ht0 : 0 ≤ t := div_nonneg hi.le hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have he : t*(v i-v j) = v i := div_mul_cancel₀ _ hd.ne'
  let q := (1-t) • (Pi.single i (1:ℝ) : I → ℝ)+t • (Pi.single j (1:ℝ) : I → ℝ)
  refine ⟨q,⟨mix_to_vertex_mem (single_mem_stdSimplex ℝ i) j ht0 ht1,?_⟩,?_⟩
  · change mixDot v q = 0
    dsimp only [q]
    rw [mixDot_line,mixDot_vertex,mixDot_vertex]
    nlinarith only [he]
  · dsimp only [q]
    rw [mixDot_line,mixDot_vertex,mixDot_vertex]
    unfold tieValue
    apply (eq_div_iff hd.ne').2
    calc
      _ = (v i-v j)*z i - (t*(v i-v j))*z i + (t*(v i-v j))*z j := by ring
      _ = _ := by rw [he]; ring

/-- The exact finite pair inequalities give an affine envelope z_i ≤ L+c v_i.
On the zero slice the slope term integrates to zero. -/
private theorem zero_slice_envelope (v z : I → ℝ) (L : ℝ)
    (hplus : ∃ i, 0 < v i)
    (h0 : ∀ i, v i = 0 → z i ≤ L)
    (hp : ∀ i j, 0 < v i → v j < 0 → tieValue v z i j ≤ L) :
    ∃ c : ℝ, ∀ i, z i ≤ L+c*v i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < v i)
  obtain ⟨k,hk⟩ := hplus
  have hn : S.Nonempty := ⟨k,by simp [S,hk]⟩
  let slope := fun i => (z i-L)/v i
  let c := S.sup' hn slope
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hn slope
  have hjp : 0 < v j := (Finset.mem_filter.mp hj).2
  refine ⟨c,?_⟩
  intro i
  rcases lt_trichotomy (v i) 0 with hi | hi | hi
  · have h := hp j i hjp hi
    have hh := (div_le_iff₀ (show 0 < v j-v i by linarith)).mp h
    change ((-v i)*z j+v j*z i) ≤ L*(v j-v i) at hh
    have hc : c = (z j-L)/v j := he
    have hc' : c*v j = z j-L := by rw [hc]; exact div_mul_cancel₀ _ hjp.ne'
    have haux : (z i-(L+c*v i))*v j ≤ 0 := by
      nlinarith only [hh,congrArg (fun x : ℝ => x*v i) hc']
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left haux hjp)
  · simpa [hi] using h0 i hi
  · have hm : i ∈ S := by simp [S,hi]
    have hs : slope i ≤ c := Finset.le_sup' slope hm
    have hh := (div_le_iff₀ hi).mp hs
    linarith

private theorem zero_slice_le (v z q : I → ℝ) (L : ℝ)
    (hq : q ∈ zeroMixture v) (hplus : ∃ i, 0 < v i)
    (h0 : ∀ i, v i = 0 → z i ≤ L)
    (hp : ∀ i j, 0 < v i → v j < 0 → tieValue v z i j ≤ L) :
    mixDot z q ≤ L := by
  obtain ⟨c,hc⟩ := zero_slice_envelope v z L hplus h0 hp
  have hmass := hq.1.2
  have htie : mixDot v q = 0 := hq.2
  calc
    _ ≤ ∑ i, q i*(L+c*v i) := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hq.1.1 i))
    _ = (∑ i, q i)*L+c*mixDot v q := by
      simp only [mixDot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = L := by rw [hmass,htie]; ring

/-- Exact finite constraint replacement for the absolute support functional
in the six original LPs. No background LP duality or vertex oracle. -/
theorem zeroSupport_le_iff_exact_tie_tests (v z : I → ℝ) (L : ℝ)
    (hplus : ∃ i, 0 < v i) (hminus : ∃ i, v i < 0) :
    zeroSupport v z ≤ L ↔
      (∀ i, v i = 0 → |z i| ≤ L) ∧
      (∀ i j, 0 < v i → v j < 0 → |tieValue v z i j| ≤ L) := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      have H : (Pi.single i (1:ℝ) : I → ℝ) ∈ zeroMixture v := by
        refine ⟨single_mem_stdSimplex ℝ i,?_⟩
        change mixDot v (Pi.single i 1) = 0
        rwa [mixDot_vertex]
      have hh := (zeroSupport_upper_at v z _ H).trans h
      rwa [mixDot_vertex] at hh
    · intro i j hi hj
      obtain ⟨q,hq,he⟩ := tie_pair_witness v z i j hi hj
      rw [← he]
      exact (zeroSupport_upper_at v z q hq).trans h
  · rintro ⟨h0,hp⟩
    obtain ⟨q,hq,he⟩ := zeroSupport_attains v z hplus hminus
    rw [← he]
    have hu := zero_slice_le v z q L hq hplus
      (fun i h => (le_abs_self _).trans (h0 i h))
      (fun i j h k => (le_abs_self _).trans (hp i j h k))
    have hl : mixDot (-z) q ≤ L := by
      apply zero_slice_le v (-z) q L hq hplus
      · intro i h
        exact (neg_le_abs _).trans (h0 i h)
      · intro i j h k
        have hE : tieValue v (-z) i j = -tieValue v z i j := by
          unfold tieValue
          simp only [Pi.neg_apply]
          ring
        rw [hE]
        exact (neg_le_abs _).trans (hp i j h k)
    rw [show mixDot (-z) q = -mixDot z q by simp [mixDot,Finset.sum_neg_distrib]] at hl
    exact abs_le.mpr ⟨by linarith,hu⟩

#print axioms zeroSupport_le_iff_exact_tie_tests
end
end O34
