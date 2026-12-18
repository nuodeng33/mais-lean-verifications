import O53GaussianMotionPopulation
import O53OriginalSmallNeuronEndpoint
import O53GaussianMotionEndpoints

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

/-- Refine the previous stable open Gaussian core so every hit also
satisfies the smallness hypothesis of the actual endpoint theorem. -/
theorem stable_small_standardized_core (U : Set (RawTriple G)) (ho : IsOpen U)
    (hne : U.Nonempty)
    (nonzero : ∀ x ∈ U, 0 < ‖embedRawTriple x‖)
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ S : Set (RawTriple G), IsOpen S ∧ S.Nonempty ∧
      ∀ τ : ℝ, 0 < τ → ∀ x ∈ scaleTriple τ '' S,
        0 < ‖embedRawTriple x‖ ∧ 32*(B/τ)*‖embedRawTriple x‖ < 1 ∧
        ∀ y : RawTriple G, ‖embedRawTriple y-embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ → y∈U := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp ho u hu
  let C := ‖embedRawTriple u‖+1
  have Ch : ‖embedRawTriple u‖ < C := lt_add_one _
  have Cp : 0 < C := (norm_nonneg _).trans_lt Ch
  let cap := 1/(64*(B+1)*C)
  have capP : 0 < cap := by dsimp [cap]; positivity
  obtain ⟨s,hs,hcap,small⟩ := choose_one_shrink_for_all_positive_initialization_scales B C
    (r/2) cap hB (half_pos hr) capP
  let S := standardMotionCore u r C s
  refine ⟨S,core_open u r C s,core_nonempty u r C s hr hs Ch,?_⟩
  intro τ hτ x hx
  rcases hx with ⟨z,hz,rfl⟩
  let w : RawTriple G := s⁻¹ • z
  have hw : w∈localMotionSeed u r C := hz
  have xe : scaleTriple τ z = (τ*s) • w := by
    change τ • z = (τ*s) • (s⁻¹ • z)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  have room (y : RawTriple G) (hy : ‖embedRawTriple y-embedRawTriple (scaleTriple τ z)‖ ≤
      8*B*‖embedRawTriple (scaleTriple τ z)‖^2/τ) : y∈U := by
    rw [xe] at hy
    exact motion_member U hom u w y r C s B τ hs hτ hB within hw (small τ hτ) hy
  have xU := room (scaleTriple τ z) (by rw [sub_self,norm_zero]; positivity)
  refine ⟨nonzero _ xU,?_,room⟩
  have wC : ‖embedRawTriple w‖ ≤ C := hw.2.le
  have den : 0 < 64*(B+1)*C := by positivity
  have sm := (le_div_iff₀ den).1 hcap
  have D : 32*B*s*‖embedRawTriple w‖ ≤ 32*B*s*C :=
    mul_le_mul_of_nonneg_left wC (by positivity)
  have R : 32*(B/τ)*‖embedRawTriple (scaleTriple τ z)‖ = 32*B*s*‖embedRawTriple w‖ := by
    rw [xe,norm_scaled _ _ (mul_pos hτ hs)]
    field_simp
  rw [R]
  have P : 0 ≤ 64*s*C := by positivity
  nlinarith only [D,sm,P]

/-- Recover all three original channels from the physical limiting vector. -/
def tripleOfPhysical (z : JointPhysicalRaw G) : RawTriple G :=
  (fun g => z (0,g), fun g => z (1,g), fun g => z (2,g))

omit [Group G] [Fintype G] in
theorem embed_tripleOfPhysical (z : JointPhysicalRaw G) :
    embedRawTriple (tripleOfPhysical z) = z := by
  ext ⟨i,g⟩
  fin_cases i <;> simp [embedRawTriple,tripleOfPhysical]

variable [DecidableEq G] {m : ℕ}

theorem small_core_trajectory_inside
    (U S : Set (RawTriple G)) (B τ : ℝ) (hB : 0 ≤ B) (hτ : 0 < τ)
    (core : ∀ x ∈ scaleTriple τ '' S,
      0 < ‖embedRawTriple x‖ ∧ 32*(B/τ)*‖embedRawTriple x‖ < 1 ∧
        ∀ y : RawTriple G, ‖embedRawTriple y-embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ → y∈U)
    (θ : ℝ → Fin m → Neuron G) (i : Fin m) (x : RawTriple G) (hx : x ∈ scaleTriple τ '' S)
    (init : packedNeuron (θ 0) i = embedRawTriple x)
    (hG : 1 < Fintype.card G)
    (flow : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s => packedNeuron (θ s) j) (originalVelocity (θ t) j) t)
    (budget : ∀ T ≥ 0, (∫ s in 0..T, fullResidual (θ s)) ≤ B/τ) :
    (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ U) ∧
      ∃ y ∈ U, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y)) := by
  obtain ⟨positive,small,stable⟩ := core x hx
  obtain ⟨move,limit,_⟩ := original_small_neuron_endpoint θ i (B/τ) (div_nonneg hB hτ.le) hG
    flow budget (init.symm ▸ positive) (init.symm ▸ small)
  have D (t : ℝ) (ht : 0 ≤ t) :
      ‖packedNeuron (θ t) i-embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ := by
    have v := move t ht
    change ‖packedNeuron (θ t) i - packedNeuron (θ 0) i‖ ≤
      8*(B/τ)*‖packedNeuron (θ 0) i‖^2 at v
    rw [init] at v
    exact v.trans (by ring_nf; exact le_rfl)
  refine ⟨fun t ht => stable _ (D t ht),?_⟩
  let y := tripleOfPhysical (packedNeuron (θ 0) i + ∫ t in Ioi 0, originalVelocity (θ t) i)
  have Y : Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y)) := by
    simpa only [y,embed_tripleOfPhysical] using limit
  have d : ‖embedRawTriple y-embedRawTriple x‖ ≤ 8*B*‖embedRawTriple x‖^2/τ :=
    physical_displacement_le_at_limit x y
      (fun t => ((θ t i).u,(θ t i).v,(θ t i).w)) _ Y
      ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => D t ht))
  exact ⟨y,stable y d,Y⟩

/-- A positive, scale-independent population remains in its original
open cone, and the same neurons have finite endpoints in that cone. -/
theorem small_cone_population_has_endpoints
    (U : Set (RawTriple G)) (ho : IsOpen U) (hne : U.Nonempty)
    (nonzero : ∀ x ∈ U, 0 < ‖embedRawTriple x‖)
    (hom : ∀ {p : RawTriple G}, p ∈ U → ∀ a : ℝ, 0 < a → a • p ∈ U)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ p : ℝ, 0 < p ∧ ∀ (τ : ℝ) (m : ℕ), 0 < τ → 0 < m →
      ∃ Bad : Set (Fin m → RawTriple G),
        (independentSamples (originalIndependentGaussianTriple (G:=G) (standardizedVariance τ)) m) Bad ≤
          ENNReal.ofReal (4*(1-p)/((m:ℝ)*p)) ∧
        ∀ x ∉ Bad, ∀ θ : ℝ → Fin m → Neuron G,
          θ 0 = sampleBornNeuron x → 1 < Fintype.card G →
          (∀ t ≥ 0, ∀ j, HasDerivAt (fun s => packedNeuron (θ s) j) (originalVelocity (θ t) j) t) →
          (∀ T ≥ 0, (∫ s in 0..T, fullResidual (θ s)) ≤ B/τ) →
          ∃ I : Finset (Fin m), (m:ℝ)*p/2 ≤ (I.card:ℝ) ∧
            ∀ i∈I, (∀ t ≥ 0, ((θ t i).u,(θ t i).v,(θ t i).w) ∈ U) ∧
              ∃ y ∈ U, Tendsto (fun t => packedNeuron (θ t) i) atTop (𝓝 (embedRawTriple y)) := by
  classical
  obtain ⟨S,hS,hSN,core⟩ := stable_small_standardized_core U ho hne nonzero hom B hB
  obtain ⟨p,hp,prob⟩ := scaled_core_standard_hit_rate_has_uniform_finite_width_bound hS hSN
  refine ⟨p,hp,fun τ m hτ hm => ?_⟩
  let K := scaleTriple τ '' S
  let Bad := {x : Fin m → RawTriple G | coreHitCount K m x < (m:ℝ)*p/2}
  refine ⟨Bad,prob τ hτ.ne' m hm,fun x hx θ init hG flow budget => ?_⟩
  let I := Finset.univ.filter (fun i : Fin m => x i ∈ K)
  have count : coreHitCount K m x = (I.card:ℝ) := by
    calc
      coreHitCount K m x = ∑ i ∈ I, (1:ℝ) := by
        simp only [I,Finset.sum_filter,Finset.sum_apply,coreHitCount,coreIndicator,Set.indicator_apply]
      _ = (I.card:ℝ) := by simp
  have enough : (m:ℝ)*p/2 ≤ coreHitCount K m x := le_of_not_gt hx
  refine ⟨I,count ▸ enough,fun i hi => ?_⟩
  have hit : x i ∈ K := (Finset.mem_filter.mp hi).2
  exact small_core_trajectory_inside U S B τ hB hτ (core τ hτ) θ i (x i) hit
    (by rw [init]; rfl) hG flow budget

#print axioms stable_small_standardized_core
#print axioms small_core_trajectory_inside
#print axioms small_cone_population_has_endpoints
end
end MAIS.O53
