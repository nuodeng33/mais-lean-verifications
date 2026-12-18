import O53FiniteOrbitSelection

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem noncommuting_group_has_four (a b : G) (h : a*b ≠ b*a) :
    3 < Fintype.card G := by
  classical
  have a₁ : a ≠ 1 := fun e => h (by simp [e])
  have b₁ : b ≠ 1 := fun e => h (by simp [e])
  have ab : a ≠ b := fun e => h (by simp [e])
  have aab : a ≠ a*b := by
    intro e
    apply b₁
    exact mul_left_cancel (show a*b = a*1 from e.symm.trans (mul_one a).symm)
  have bab : b ≠ a*b := by
    intro e
    apply a₁
    exact mul_right_cancel (show a*b = 1*b from e.symm.trans (one_mul b).symm)
  have ab₁ : a*b ≠ 1 := by
    intro e
    have opp : b*a = 1 := by
      apply mul_left_cancel (a:=a)
      simp [← mul_assoc,e]
    exact h (e.trans opp.symm)
  let T : Finset G := {a,b,a*b,1}
  have ct : T.card=4 := by
    simp [T, Finset.card_insert_of_notMem,ab, aab, bab, a₁, b₁, ab₁]
  have cap := Finset.card_le_univ T
  omega

/-- All three claims with the entire original family selected internally.
Only genuine noncommutativity, not availability of a spectrum or a
covering family, is assumed of the group. -/
theorem original_three_claims_all_orbits
    (na : ∃ a b : G, a*b ≠ b*a)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    ∃ n ≥ 2, ∃ f : Fin n → OriginalOrbitLabel G,
    Pairwise (fun i j => (f i).orthogonal (f j)) ∧
    (∀ x : OriginalOrbitLabel G, ∃ i, Nonempty (Representation.Equiv (f i).rep x.rep) ∨
        Nonempty (Representation.Equiv (conjugateCoefficientAction (f i).rep) x.rep)) ∧
    let U := actualOrbitBlocks (fun i => (f i).dim) (fun i => (f i).rep)
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧
      ∃ (p : G × G × Bool → ℝ) (q : Option (Fin n ⊕ Fin n) → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
        let M := κ*(m:ℝ)*τ^3/2
        Real.log (2*(Fintype.card G : ℝ)^2*((Fintype.card G-1 : ℕ) : ℝ)) ≤ M →
        2*(Fintype.card G : ℝ)^2*Real.log (Fintype.card G : ℝ) ≤ M →
        ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          (∑ j, ENNReal.ofReal (4*(1-p j)/((m:ℝ)*p j))) +
          termMarginFailure (G:=G) κ m + termEnergyFailure (G:=G) m +
          (∑ j, ENNReal.ofReal (4*(1-q j)/((m:ℝ)*q j))) ∧
        ∀ x ∉ Bad, ∃ θ : ℝ → Fin m → Neuron G, θ 0 = sampleBornNeuron x ∧
          (∀ t ≥ 0, ∀ i, HasDerivAt (fun v => packedNeuron (θ v) i) (originalVelocity (θ t) i) t) ∧
          (∀ T ≥ 0, (∫ v in 0..T, fullResidual (θ v)) ≤ (5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          (∫⁻ t in Ioi 0, ENNReal.ofReal (fullResidual (θ t))) ≤
            ENNReal.ofReal ((5*B+2*(6*(Fintype.card G : ℝ))/(3*κ))/τ) ∧
          Tendsto (fun t => loss (θ t)) atTop (𝓝 0) ∧
          (∀ a b c : G, c ≠ a*b →
            Tendsto (fun t => logit (θ t) a b (a*b)-logit (θ t) a b c) atTop atTop) ∧
          Tendsto (fun t => originalRadius (θ t)) atTop atTop ∧
          (∃ S : Finset (Fin m), (m:ℝ)*q none/2 ≤ (S.card:ℝ) ∧
            ∀ i∈S, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ mixedOpen U δ) ∧
              ∃ y ∈ mixedOpen U δ, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y))) ∧
          (∀ t ≥ 0, (∑ i, ((paperPureIndices (U i) δ (θ t)).card:ℝ)/m) ≤ 1-q none/2) ∧
          (∀ i, ∃ S : Finset (Fin m), (m:ℝ)*q (some (.inl i))/2 ≤ (S.card:ℝ) ∧
            ∀ k ∈ S, ∀ t ≥ 0, paperPure (U i) δ (θ t k).u (θ t k).v (θ t k).w) ∧
          (∀ i, ∀ t ≥ 0, q (some (.inr i))/2 ≤
            ((paperPureIndices (U i) δ₂ (θ t)).card:ℝ)/m -
            ((paperPureIndices (U i) δ₁ (θ t)).card:ℝ)/m) := by
  obtain ⟨a,b,ne⟩ := na
  have big := noncommuting_group_has_four a b ne
  have a₁ : a ≠ 1 := fun e => ne (by simp [e])
  obtain ⟨n,n₂,f,hf,cover⟩ := complete_original_orbit_family big a a₁
  have d (i j : Fin n) (ne : i ≠ j) := OriginalOrbitLabel.orthogonal_iff.mp (hf ne)
  letI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩⟩
  obtain ⟨B,κ,hB,hκ,p,q,hp,hq,H⟩ := original_three_claims_for_orbit_family
    (fun i => (f i).dim) (fun i => (f i).rep) (fun i => (f i).simple)
    (fun i j ne => (d i j ne).1) (fun i j ne => (d i j ne).2) (fun i => (f i).nt)
    δ δ₁ δ₂ δpos δsmall h₁ h₁₂ h₂
  exact ⟨n,n₂,f,hf,cover,B,κ,hB,hκ,p,q,hp,hq,
    fun τ m hτ hm => H τ m hτ hm (by omega)⟩

#print axioms noncommuting_group_has_four
#print axioms original_three_claims_all_orbits
end
end MAIS.O53
