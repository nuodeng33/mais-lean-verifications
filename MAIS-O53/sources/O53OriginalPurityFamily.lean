import O53OriginalJointTraining

open Set Filter
open scoped Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Mixed at the stipulated tolerance, pure at that tolerance, and
between a second pair of stipulated tolerances, for every orbit. -/
def originalClaimCones {I : Type*} (U : I → Submodule ℝ (PhysicalWeights G))
    (δ δ₁ δ₂ : ℝ) : Option (I ⊕ I) → Set (RawTriple G)
  | none => mixedOpen U δ
  | some (.inl i) => bandOpen (U i) (δ/2) δ
  | some (.inr i) => bandOpen (U i) δ₁ δ₂

theorem originalClaimCones_qualified {I : Type*} [Fintype I] [Nontrivial I]
    (dim : I → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (dim i) → ℂ))
    (simple : ∀ i, Representation.IsIrreducible (ρ i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (distinctConj : ∀ i j, i ≠ j →
      IsEmpty (Representation.Equiv (conjugateCoefficientAction (ρ i)) (ρ j)))
    (nt : ∀ i, ∃ g, ρ i g ≠ ρ i 1)
    (δ δ₁ δ₂ : ℝ) (δpos : 0 < δ) (δsmall : δ < 1/2)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1/2) :
    let S := originalClaimCones (actualOrbitBlocks dim ρ) δ δ₁ δ₂
    (∀ j, IsOpen (S j)) ∧ (∀ j, (S j).Nonempty) ∧
      (∀ j x, x ∈ S j → 0 < ‖embedRawTriple x‖) ∧
      (∀ j {x : RawTriple G}, x ∈ S j → ∀ a : ℝ, 0 < a → a • x ∈ S j) := by
  classical
  let U := actualOrbitBlocks dim ρ
  have cores (i : I) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1/2) :
      IsOpen (mixedOpen U b) ∧ (mixedOpen U b).Nonempty ∧
      IsOpen (bandOpen (U i) a b) ∧ (bandOpen (U i) a b).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact actual_nontrivial_orbits_mixed_and_band_open dim ρ simple distinct distinctConj
      (Ne.symm hj) (nt i) (nt j) a b ha hab hb
  have H (i : I) := cores i (δ/2) δ (by linarith) (by linarith) δsmall
  have K (i : I) := cores i δ₁ δ₂ h₁.le h₁₂ h₂
  let i₀ : I := Classical.choice (inferInstance : Nonempty I)
  change (∀ j, IsOpen (originalClaimCones U δ δ₁ δ₂ j)) ∧
    (∀ j, (originalClaimCones U δ δ₁ δ₂ j).Nonempty) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rcases j with _ | (i | i)
    · exact (H i₀).1
    · exact (H i).2.2.1
    · exact (K i).2.2.1
  · intro j
    rcases j with _ | (i | i)
    · exact (H i₀).2.1
    · exact (H i).2.2.2
    · exact (K i).2.2.2
  · intro j x hx
    apply total_energy_implies_physical_nonzero
    rcases j with _ | (i | i)
    · exact (show x ∈ mixedOpen U δ from hx).1
    · exact (show x ∈ bandOpen (U i) (δ/2) δ from hx).1
    · exact (show x ∈ bandOpen (U i) δ₁ δ₂ from hx).1
  · intro j x hx a ha
    rcases j with _ | (i | i)
    · exact mixedOpen_positive_homogeneous U δ hx a ha
    · exact bandOpen_positive_homogeneous (U i) (δ/2) δ hx a ha
    · exact bandOpen_positive_homogeneous (U i) δ₁ δ₂ hx a ha


/-- Count the actual purity predicate, allowing equality at the
threshold and excluding zero centered energy. -/
def paperPureIndices {m : ℕ} (U : Submodule ℝ (PhysicalWeights G))
    (δ : ℝ) (f : Fin m → Neuron G) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => paperPure U δ (f i).u (f i).v (f i).w)

theorem mem_paperPureIndices {m : ℕ} (U : Submodule ℝ (PhysicalWeights G))
    (δ : ℝ) (f : Fin m → Neuron G) (i : Fin m) :
    i ∈ paperPureIndices U δ f ↔ paperPure U δ (f i).u (f i).v (f i).w := by
  classical
  simp [paperPureIndices]

theorem counted_purity_mono {m : ℕ} (U : Submodule ℝ (PhysicalWeights G))
    (δ₁ δ₂ : ℝ) (h : δ₁ ≤ δ₂) (f : Fin m → Neuron G) :
    paperPureIndices U δ₁ f ⊆ paperPureIndices U δ₂ f := by
  intro i hi
  rw [mem_paperPureIndices] at hi ⊢
  exact ⟨hi.1, (show 1-δ₂ ≤ 1-δ₁ by linarith).trans hi.2⟩

theorem original_band_fraction_gap {m : ℕ} (U : Submodule ℝ (PhysicalWeights G))
    (δ₁ δ₂ : ℝ) (h : δ₁ ≤ δ₂) (hm : 0 < m) (f : Fin m → Neuron G)
    (S : Finset (Fin m)) (p : ℝ) (hp : (m:ℝ)*p/2 ≤ (S.card:ℝ))
    (band : ∀ i ∈ S, ((f i).u,(f i).v,(f i).w) ∈ bandOpen U δ₁ δ₂) :
    p/2 ≤ ((paperPureIndices U δ₂ f).card:ℝ)/m -
      ((paperPureIndices U δ₁ f).card:ℝ)/m := by
  classical
  let A := paperPureIndices U δ₁ f
  let B := paperPureIndices U δ₂ f
  have AB : A ⊆ B := counted_purity_mono U δ₁ δ₂ h f
  have HS : S ⊆ B \ A := by
    intro i hi
    obtain ⟨yes,no⟩ := strict_band_region_separates_original_thresholds U δ₁ δ₂ _ (band i hi)
    exact Finset.mem_sdiff.mpr ⟨(mem_paperPureIndices U δ₂ f i).mpr yes,
      fun e => no ((mem_paperPureIndices U δ₁ f i).mp e)⟩
  have HB : (S.card:ℝ) ≤ (B.card:ℝ) - (A.card:ℝ) := by
    have bd := Finset.card_le_card HS
    rw [Finset.card_sdiff_of_subset AB] at bd
    have hnat : S.card + A.card ≤ B.card := by
      have e := Finset.card_le_card AB
      omega
    have hreal : (S.card:ℝ) + (A.card:ℝ) ≤ (B.card:ℝ) := by exact_mod_cast hnat
    linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change p/2 ≤ (B.card:ℝ)/m - (A.card:ℝ)/m
  rw [← sub_div]
  apply (le_div_iff₀ hm').mpr
  calc
    p/2*(m:ℝ) = (m:ℝ)*p/2 := by ring
    _ ≤ (S.card:ℝ) := hp
    _ ≤ (B.card:ℝ) - (A.card:ℝ) := HB

#print axioms original_band_fraction_gap

#print axioms originalClaimCones_qualified
end
end MAIS.O53
