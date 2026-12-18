import O34SegmentCandidates
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Sqrt

namespace MAIS_O34Segment
open Polynomial Set
noncomputable section

def stationaryP {K : Type*} [Semiring K] (a b c : K) : K[X] :=
  monomial 2 a + monomial 1 b + monomial 0 c

theorem stationary_degree {K : Type*} [Semiring K] (a b c : K) :
    (stationaryP a b c).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h2 : n ≠ 2 := by omega
  have h1 : n ≠ 1 := by omega
  have h0 : n ≠ 0 := by omega
  simp [stationaryP,coeff_monomial,Ne.symm h2,Ne.symm h1,coeff_C,h0]

private theorem stationary_ne {K : Type*} [Semiring K] (a b c : K)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    stationaryP a b c ≠ 0 := by
  intro he
  have h2 := congrArg (fun p : K[X] => p.coeff 2) he
  have h1 := congrArg (fun p : K[X] => p.coeff 1) he
  have h0 := congrArg (fun p : K[X] => p.coeff 0) he
  simp [stationaryP,coeff_monomial] at h2 h1 h0
  exact h.elim (fun hh => hh h2) (fun hh => hh.elim (fun h' => h' h1) (fun h' => h' h0))

/-- Explicit real quadratic roots, including the repeated root and no-real-root cases. -/
theorem proper_quadratic_formula (a b c t : ℝ) (ha : a ≠ 0) :
    a*t^2+b*t+c = 0 ↔
      0 ≤ b^2-4*a*c ∧
      (t = (-b+Real.sqrt (b^2-4*a*c))/(2*a) ∨ t = (-b-Real.sqrt (b^2-4*a*c))/(2*a)) := by
  let d := b^2-4*a*c
  have hden : 2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hfactor : (2*a*t+b)^2-d = (4*a)*(a*t^2+b*t+c) := by dsimp [d]; ring
  constructor
  · intro ht
    have hs : (2*a*t+b)^2 = d := by rw [ht, mul_zero,sub_eq_zero] at hfactor; exact hfactor
    have hd : 0 ≤ d := hs ▸ sq_nonneg _
    have hr := Real.sq_sqrt hd
    have hf : (2*a*t+b-Real.sqrt d)*(2*a*t+b+Real.sqrt d) = 0 := by nlinarith only [hs,hr]
    refine ⟨hd,?_⟩
    rcases mul_eq_zero.mp hf with hf | hf
    · left; apply (eq_div_iff hden).2; linarith
    · right; apply (eq_div_iff hden).2; linarith
  · rintro ⟨hd,he⟩
    have hr := Real.sq_sqrt hd
    have hsq : (2*a*t+b)^2 = d := by
      rcases he with ht | ht
      · have he := (eq_div_iff hden).1 ht
        have he' : 2*a*t+b = Real.sqrt d := by linarith
        rw [he',hr]
      · have he := (eq_div_iff hden).1 ht
        have he' : 2*a*t+b = -Real.sqrt d := by linarith
        rw [he',neg_sq,hr]
    have hz : (4*a)*(a*t^2+b*t+c)=0 := by rw [← hfactor,hsq,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) ha)

def candidateSet (A B u v : ℝ) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 ((stationaryP (c2 u v) (c1 A B u v) (c0 A B u v)).roots.toFinset.filter
      fun t => t ∈ Ioo (0:ℝ) 1 ∧ (A+u*t)*(B+v*t) < 0))

theorem mem_candidateSet (A B u v t : ℝ) :
    t ∈ candidateSet A B u v ↔ SegmentCandidate A B u v t := by
  classical
  simp only [candidateSet,Finset.mem_insert,Finset.mem_filter,Multiset.mem_toFinset,
    Polynomial.mem_roots',SegmentCandidate]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨⟨hn,hp⟩,ht,hx⟩
    have hd : c2 u v ≠ 0 ∨ c1 A B u v ≠ 0 ∨ c0 A B u v ≠ 0 := by
      by_contra! h
      exact hn (by simp [stationaryP,h.1,h.2.1,h.2.2])
    exact ⟨ht,hx,hd,by simpa [stationaryP,mul_comm] using hp⟩
  · rintro ⟨ht,hx,hn,hp⟩
    exact ⟨⟨stationary_ne _ _ _ hn,by simpa [stationaryP,mul_comm] using hp⟩,ht,hx⟩

theorem candidate_card_le_four (A B u v : ℝ) : (candidateSet A B u v).card ≤ 4 := by
  classical
  have h : (stationaryP (c2 u v) (c1 A B u v) (c0 A B u v)).roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (stationary_degree _ _ _))
  unfold candidateSet
  have h' := Finset.card_filter_le
    (s := (stationaryP (c2 u v) (c1 A B u v) (c0 A B u v)).roots.toFinset)
    (p := fun t => t ∈ Ioo (0:ℝ) 1 ∧ (A+u*t)*(B+v*t) < 0)
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (h'.trans h) 1)) 1

theorem exact_finite_segment (A B u v : ℝ) :
    (candidateSet A B u v).card ≤ 4 ∧
      ∃ t ∈ candidateSet A B u v, ∀ r ∈ Icc (0:ℝ) 1,
        segScore A B u v r ≤ segScore A B u v t := by
  obtain ⟨t,ht,h⟩ := exact_segment_candidate_max A B u v
  exact ⟨candidate_card_le_four _ _ _ _,t,(mem_candidateSet _ _ _ _ _).2 ht,h⟩

/-- Every nonzero stationary polynomial remains of degree at most two over
any field of definition of its three coefficients. -/
theorem stationary_algebraic_over_coefficients {K : Type*} [Field K] [Algebra K ℝ]
    (a b c : K) (t : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (he : algebraMap K ℝ a*t^2 + algebraMap K ℝ b*t + algebraMap K ℝ c = 0) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ 2 ∧ aeval t p = 0 := by
  refine ⟨stationaryP a b c,stationary_ne _ _ _ h,stationary_degree _ _ _,?_⟩
  simpa [stationaryP,Algebra.smul_def,mul_comm] using he

def orderedProfilePairs : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter fun ij => ij.1 ≤ ij.2

set_option maxRecDepth 10000 in
theorem ordered_profile_pair_count : orderedProfilePairs.card = 136 := by decide

#print axioms proper_quadratic_formula
#print axioms exact_finite_segment
#print axioms stationary_algebraic_over_coefficients
#print axioms ordered_profile_pair_count
end
end MAIS_O34Segment
