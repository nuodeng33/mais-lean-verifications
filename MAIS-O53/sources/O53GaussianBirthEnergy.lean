import O53GaussianBirthMargin
namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {G : Type*} [Fintype G]

def sampleBornNeuron {m : ℕ} (p : Fin m → RawTriple G) (i : Fin m) : Neuron G :=
  ⟨(p i).1,(p i).2.1,(p i).2.2⟩

variable [DecidableEq G]
omit [Fintype G] [DecidableEq G] in
theorem original_packed_birth_identifies_state {m : ℕ}
    (θ : Fin m → Neuron G) (p : Fin m → RawTriple G)
    (H : ∀ i, packedNeuron θ i = embedRawTriple (p i)) :
    θ = sampleBornNeuron p := by
  funext i
  have u : (θ i).u = (p i).1 := by
    funext g
    simpa [packedNeuron,embedRawTriple] using congrArg (fun z : JointPhysicalRaw G => z ((0:Fin 3),g)) (H i)
  have v : (θ i).v = (p i).2.1 := by
    funext g
    simpa [packedNeuron,embedRawTriple] using congrArg (fun z : JointPhysicalRaw G => z ((1:Fin 3),g)) (H i)
  have w : (θ i).w = (p i).2.2 := by
    funext g
    simpa [packedNeuron,embedRawTriple] using congrArg (fun z : JointPhysicalRaw G => z ((2:Fin 3),g)) (H i)
  cases h : θ i
  simp_all [sampleBornNeuron]

def bornEnergyCoordinate (k : Fin 3 × G) (p : RawTriple G) : ℝ :=
  embedRawTriple p k

def bornNeuronEnergy (p : RawTriple G) : ℝ := ‖embedRawTriple p‖^2

omit [DecidableEq G] in
theorem born_neuron_energy_is_coordinate_sum (p : RawTriple G) :
    bornNeuronEnergy p = ∑ k, (bornEnergyCoordinate k p)^2 := by
  rw [bornNeuronEnergy,PiLp.norm_sq_eq_of_L2]
  simp only [bornEnergyCoordinate,Real.norm_eq_abs,sq_abs]

omit [DecidableEq G] in
theorem gaussian_born_coordinate_preserving (v : ℝ≥0) (k : Fin 3 × G) :
    MeasurePreserving (bornEnergyCoordinate k)
      (originalIndependentGaussianTriple (G:=G) v) (gaussianReal 0 v) := by
  let γ := gaussianChannel (G:=G) v
  let : IsProbabilityMeasure γ := by unfold γ gaussianChannel; infer_instance
  let : IsProbabilityMeasure (γ.prod γ) := by infer_instance
  have P : MeasurePreserving Prod.fst (γ.prod (γ.prod γ)) γ :=
    measurePreserving_fst
  have Q : MeasurePreserving Prod.snd (γ.prod (γ.prod γ)) (γ.prod γ) :=
    measurePreserving_snd
  have Q₁ : MeasurePreserving Prod.fst (γ.prod γ) γ := measurePreserving_fst
  have Q₂ : MeasurePreserving Prod.snd (γ.prod γ) γ := measurePreserving_snd
  rcases k with ⟨j,k⟩
  have J := measurePreserving_eval (μ:=fun _ : G => gaussianReal 0 v) k
  fin_cases j
  · exact J.comp P
  · exact J.comp (Q₁.comp Q)
  · exact J.comp (Q₂.comp Q)

omit [DecidableEq G] in
theorem gaussian_born_neuron_energy_moments (v : ℝ≥0) :
    let μ := originalIndependentGaussianTriple (G:=G) v
    MemLp (bornNeuronEnergy (G:=G)) 2 μ ∧
      (∫ p, bornNeuronEnergy p ∂μ) = 3*(Fintype.card G : ℝ)*(v:ℝ) := by
  intro μ
  let : IsProbabilityMeasure μ := by dsimp [μ,originalIndependentGaussianTriple,gaussianChannel]; infer_instance
  let γ := gaussianReal 0 v
  have L4 : MemLp (fun z : ℝ => z) 4 γ := memLp_id_gaussianReal' _ (by norm_num)
  have P4 := L4.integrable_norm_pow (p:=4) (by decide)
  have L2 : MemLp (fun z : ℝ => z^2) 2 γ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert P4 using 1
    ext z
    simp [Real.norm_eq_abs]
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs]
  have E : (∫ z : ℝ, z^2 ∂γ) = (v:ℝ) := by
    have V := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    have f : Measurable (fun z : ℝ => z) := measurable_id
    rw [variance_eq_integral f.aemeasurable] at V
    simpa [integral_id_gaussianReal,γ] using V
  have Q (k : Fin 3 × G) : MemLp (fun p => (bornEnergyCoordinate k p)^2) 2 μ :=
    L2.comp_measurePreserving (gaussian_born_coordinate_preserving v k)
  have C (k : Fin 3 × G) : (∫ p, (bornEnergyCoordinate k p)^2 ∂μ)=(v:ℝ) := by
    have H := gaussian_born_coordinate_preserving v k
    change (∫ z : ℝ, z^2 ∂gaussianReal 0 v) = (v:ℝ) at E
    rw [← H.map_eq] at E
    rw [integral_map H.measurable.aemeasurable (show AEStronglyMeasurable (fun z : ℝ => z^2) _ from (measurable_id.pow_const 2).aestronglyMeasurable)] at E
    exact E
  have same : bornNeuronEnergy (G:=G) = fun p => ∑ k, (bornEnergyCoordinate k p)^2 :=
    funext born_neuron_energy_is_coordinate_sum
  rw [same]
  refine ⟨memLp_finsetSum Finset.univ (fun k _ => Q k),?_⟩
  rw [integral_finsetSum _ (fun k _ => (Q k).integrable (by norm_num))]
  simp [C,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,mul_assoc]

#print axioms original_packed_birth_identifies_state
#print axioms gaussian_born_neuron_energy_moments
end
end MAIS.O53
