import O53PhysicalResidualVector
open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

def neuronOfPacked (z : JointPhysicalRaw G) : Neuron G :=
  ⟨fun g => z ((0:Fin 3),g), fun g => z ((1:Fin 3),g), fun g => z ((2:Fin 3),g)⟩

def varyNeuron (θ : Fin m → Neuron G) (i : Fin m) (v : JointPhysicalRaw G) (t : ℝ) :
    Fin m → Neuron G :=
  Function.update θ i (neuronOfPacked (embedRawTriple ((θ i).u, (θ i).v, (θ i).w) + t • v))

@[simp] theorem vary_neuron_zero (θ : Fin m → Neuron G) (i : Fin m) (v : JointPhysicalRaw G) :
    varyNeuron θ i v 0 = θ := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [varyNeuron, neuronOfPacked, embedRawTriple]
  · simp [varyNeuron, Function.update_of_ne hj]

def packedLogitDirection (θ : Fin m → Neuron G) (i : Fin m) (v : JointPhysicalRaw G)
    (a b c : G) : ℝ :=
  let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
  (2 * packedX z a b * packedX v a b) * z ((2:Fin 3),c) +
    (packedX z a b)^2 * v ((2:Fin 3),c)

theorem physical_logit_deriv (θ : Fin m → Neuron G) (i : Fin m)
    (v : JointPhysicalRaw G) (a b c : G) :
    HasDerivAt (fun t => logit (varyNeuron θ i v t) a b c)
      (packedLogitDirection θ i v a b c) 0 := by
  let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
  have lin (u w : ℝ) : HasDerivAt (fun t : ℝ => u + t*w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const w |>.const_add u
  have h := ((lin (packedX z a b) (packedX v a b)).pow 2).mul
    (lin (z ((2:Fin 3),c)) (v ((2:Fin 3),c)))
  have step : HasDerivAt (fun t : ℝ =>
     margin (packedX z a b + t*packedX v a b) (z ((2:Fin 3),c) + t*v ((2:Fin 3),c)))
     (packedLogitDirection θ i v a b c) 0 := by
    convert h using 1
    · rfl
    · simp [packedLogitDirection,z,Pi.pow_apply]
  let fixed : ℝ := ∑ j ∈ Finset.univ.erase i,
    margin ((θ j).u a + (θ j).v b) ((θ j).w c)
  convert step.const_add fixed using 1
  funext t
  unfold logit
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  have rest : (∑ j ∈ Finset.univ.erase i,
    margin ((varyNeuron θ i v t j).u a + (varyNeuron θ i v t j).v b)
      ((varyNeuron θ i v t j).w c)) = fixed := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [varyNeuron,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [rest]
  simp [varyNeuron,neuronOfPacked,packedX,z]
  ring_nf

theorem physical_loss_deriv (θ : Fin m → Neuron G) (i : Fin m) (v : JointPhysicalRaw G) :
    let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
    HasDerivAt (fun t => loss (varyNeuron θ i v t))
      (- @inner ℝ _ _ (packedResidualVector θ z) v) 0 := by
  dsimp only
  let z := embedRawTriple ((θ i).u, (θ i).v, (θ i).w)
  have h := full_loss_deriv_of_logit_deriv (varyNeuron θ i v) 0
    (packedLogitDirection θ i v) (physical_logit_deriv θ i v)
  rw [vary_neuron_zero] at h
  convert h using 1
  have eq (a b c : G) : packedLogitDirection θ i v a b (a*b) -
      packedLogitDirection θ i v a b c = @inner ℝ _ _ (packedMarginGradient z a b c) v := by
    rw [packed_margin_gradient_pairing]
    unfold packedLogitDirection packedY
    dsimp [z]
    ring
  simp only [eq, packedResidualVector, real_inner_smul_left, sum_inner, div_eq_mul_inv]
  ring

#print axioms physical_logit_deriv
#print axioms physical_loss_deriv
end
end MAIS.O53
