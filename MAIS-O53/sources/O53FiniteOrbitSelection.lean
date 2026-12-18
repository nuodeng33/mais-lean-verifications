import O53OriginalClaimsForFamily
import O53SelectedComplexOrbitPair

open scoped InnerProductSpace
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem orbit_family_card_le_group {I : Type*} [Fintype I]
    (dim : I → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (orth : ∀ i j, i ≠ j → actualOrbitBlocks dim ρ j ≤ (actualOrbitBlocks dim ρ i)ᗮ) :
    Fintype.card I ≤ Fintype.card G := by
  classical
  have H (i : I) : ∃ v ∈ actualOrbitBlocks dim ρ i, v ≠ 0 := by
    letI := simple i
    obtain ⟨f,hf,fp⟩ := actual_irreducible_has_positive_identity_coeff (ρ i)
    let v := (WithLp.linearEquiv 2 ℝ (G → ℝ)).symm f
    refine ⟨v,⟨f,hf,rfl⟩,?_⟩
    intro z
    have hz : f = 0 := (WithLp.linearEquiv 2 ℝ (G → ℝ)).symm.injective
      (z.trans (map_zero _).symm)
    simp [hz] at fp
  choose b hb bn using H
  have ort : Pairwise (fun i j => ⟪b i,b j⟫_ℝ = 0) := by
    intro i j ij
    exact ((actualOrbitBlocks dim ρ i).mem_orthogonal _).mp (orth i j ij (hb j)) _ (hb i)
  have rank := (linearIndependent_of_ne_zero_of_inner_eq_zero bn ort).fintype_card_le_finrank
  simpa [PhysicalWeights, EuclideanSpace] using rank

/-- If pairwise related families have a dimension bound, a largest
family cannot have an additional unrelated element. No enumeration
of the underlying representation type is needed. -/
theorem exists_maximal_pairwise_labels {X : Type*} (R : X → X → Prop)
    (symm : ∀ {x y}, R x y → R y x)
    (cap : ℕ)
    (bound : ∀ (n : ℕ) (f : Fin n → X), Pairwise (fun i j => R (f i) (f j)) → n ≤ cap)
    (seed : ∃ f : Fin 2 → X, Pairwise (fun i j => R (f i) (f j))) :
    ∃ n ≥ 2, ∃ f : Fin n → X, Pairwise (fun i j => R (f i) (f j)) ∧
      ∀ x, ∃ i, ¬ R (f i) x := by
  classical
  let P (k : ℕ) := ∃ f : Fin k → X, Pairwise (fun i j => R (f i) (f j))
  have hcap : 2 ≤ cap := by obtain ⟨f,hf⟩ := seed; exact bound 2 f hf
  let n := Nat.findGreatest P cap
  have h₂ : 2 ≤ n := Nat.le_findGreatest hcap seed
  have hP : P n := Nat.findGreatest_spec hcap seed
  obtain ⟨f, hf⟩ := hP
  refine ⟨n,h₂,f,hf,fun x => ?_⟩
  by_contra h
  have hR (i : Fin n) : R (f i) x := by
    by_contra z
    exact h ⟨i,z⟩
  let g : Fin (n+1) → X := Fin.lastCases x f
  have hg : Pairwise (fun i j => R (g i) (g j)) := by
    intro i
    refine Fin.lastCases (motive := fun i => ∀ j, i ≠ j → R (g i) (g j)) ?_ (fun i' => ?_) i
    · intro j
      refine Fin.lastCases (motive := fun j => Fin.last n ≠ j → R (g (Fin.last n)) (g j)) ?_ (fun j' => ?_) j
      · intro e; exact (e rfl).elim
      · intro _
        simpa [g] using symm (hR j')
    · intro j
      refine Fin.lastCases (motive := fun j => i'.castSucc ≠ j → R (g i'.castSucc) (g j)) ?_ (fun j' => ?_) j
      · intro _
        simpa [g] using hR i'
      · intro e
        simpa [g] using hf (fun eq : i' = j' => e (congrArg Fin.castSucc eq))
  have ncap := bound (n+1) g hg
  exact (Nat.not_succ_le_self n) (Nat.le_findGreatest ncap (show P (n+1) from ⟨g,hg⟩))

structure OriginalOrbitLabel (G : Type*) [Group G] where
  dim : ℕ
  rep : Representation ℂ G (Fin dim → ℂ)
  simple : Representation.IsIrreducible rep
  nt : ∃ g, rep g ≠ rep 1

def OriginalOrbitLabel.orthogonal (x y : OriginalOrbitLabel G) : Prop :=
  ∀ f ∈ orbitRealCoeffSpan x.rep, ∀ k ∈ orbitRealCoeffSpan y.rep,
    (∑ g : G, f g * k g) = 0

theorem OriginalOrbitLabel.orthogonal_symm {x y : OriginalOrbitLabel G}
    (h : x.orthogonal y) : y.orthogonal x := by
  intro f hf k hk
  simpa [mul_comm] using h k hk f hf

theorem OriginalOrbitLabel.orthogonal_iff {x y : OriginalOrbitLabel G} :
    x.orthogonal y ↔ IsEmpty (Representation.Equiv x.rep y.rep) ∧
      IsEmpty (Representation.Equiv (conjugateCoefficientAction x.rep) y.rep) := by
  letI := x.simple
  letI := y.simple
  constructor
  · intro h
    have ne := orthogonal_nonzero_orbit_spans_ne x.rep y.rep
      (actual_irreducible_has_positive_identity_coeff x.rep) h
    have eq_of_e : ∀ {d} (r : Representation ℂ G (Fin d → ℂ)),
        Representation.Equiv r y.rep → orbitRealCoeffSpan r = orbitRealCoeffSpan y.rep := by
      intro d r e
      apply orbitRealCoeffSpan_eq_of_equivariant_equiv r y.rep e.toLinearEquiv
      intro g v
      exact LinearMap.congr_fun (e.isIntertwining' g) v
    refine ⟨⟨fun e => ne (eq_of_e x.rep e)⟩,⟨fun e => ne (?_)⟩⟩
    have conj : orbitRealCoeffSpan x.rep = orbitRealCoeffSpan (conjugateCoefficientAction x.rep) :=
      (orbitRealCoeffSpan_eq_of_conjugate_coeff (conjugateCoefficientAction x.rep) x.rep
        (repCoeff_conjugate_action x.rep)).symm
    exact conj.trans (eq_of_e _ e)
  · rintro ⟨a,b⟩ f hf k hk
    exact distinct_conjugacy_orbit_real_spaces_orthogonal x.rep y.rep a b hf hk

theorem OriginalOrbitLabel.orthogonal_family_card_le (n : ℕ) (f : Fin n → OriginalOrbitLabel G)
    (p : Pairwise (fun i j => (f i).orthogonal (f j))) : n ≤ Fintype.card G := by
  have d (i j : Fin n) (ne : i ≠ j) := OriginalOrbitLabel.orthogonal_iff.mp (p ne)
  have h := orbit_family_card_le_group (fun i => (f i).dim) (fun i => (f i).rep)
    (fun i => (f i).simple)
    (fun i j ne x hx => actualOrbitBlocks_orthogonal (fun k => (f k).dim) (fun k => (f k).rep)
      (fun k => (f k).simple) (fun i j ne => (d i j ne).1) (fun i j ne => (d i j ne).2)
      (Ne.symm ne) hx)
  simpa using h

theorem complete_original_orbit_family (big : 3 < Fintype.card G) (g : G) (hg : g ≠ 1) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
      Pairwise (fun i j => (f i).orthogonal (f j)) ∧
      ∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep) := by
  classical
  obtain ⟨d,e,r,s,hr,hs,nr,ns,_,_,_,_,o⟩ :=
    O53.exists_two_actual_simple_complex_orbits_with_orthogonal_real_spans big g hg
  let x : OriginalOrbitLabel G := ⟨d,r,hr,nr⟩
  let y : OriginalOrbitLabel G := ⟨e,s,hs,ns⟩
  have xy : x.orthogonal y := o
  have seed : ∃ f : Fin 2 → OriginalOrbitLabel G, Pairwise (fun i j => (f i).orthogonal (f j)) := by
    refine ⟨![x,y],?_⟩
    intro i j hn
    fin_cases i <;> fin_cases j
    · contradiction
    · exact xy
    · exact OriginalOrbitLabel.orthogonal_symm xy
    · contradiction
  obtain ⟨n,hn,f,hp,full⟩ := exists_maximal_pairwise_labels (OriginalOrbitLabel.orthogonal (G:=G))
    OriginalOrbitLabel.orthogonal_symm (Fintype.card G) OriginalOrbitLabel.orthogonal_family_card_le seed
  refine ⟨n,hn,f,hp,fun z => ?_⟩
  obtain ⟨i,hi⟩ := full z
  refine ⟨i,?_⟩
  by_contra h
  exact hi (OriginalOrbitLabel.orthogonal_iff.mpr
    ⟨⟨fun e => h (Or.inl ⟨e⟩)⟩,⟨fun e => h (Or.inr ⟨e⟩)⟩⟩)

#print axioms complete_original_orbit_family
#print axioms orbit_family_card_le_group
#print axioms exists_maximal_pairwise_labels
end
end MAIS.O53
