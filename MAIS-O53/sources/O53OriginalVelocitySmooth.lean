import O53OriginalCutoffEnergy
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped BigOperators
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G] {m : ℕ}

abbrev FlatState (m : ℕ) (G : Type*) := EuclideanSpace ℝ (Fin m × (Fin 3 × G))

def flatNeuron (z : FlatState m G) (i : Fin m) : Neuron G :=
  ⟨fun g => z (i,(0,g)), fun g => z (i,(1,g)), fun g => z (i,(2,g))⟩

omit [Fintype G] [DecidableEq G] [Mul G] in
theorem flat_pack_coord (z : FlatState m G) (i : Fin m) (j : Fin 3 × G) :
    packedNeuron (flatNeuron z) i j = z (i,j) := by
  rcases j with ⟨k,g⟩
  fin_cases k <;> simp [packedNeuron,embedRawTriple,flatNeuron]

def flatOriginalVelocity (z : FlatState m G) : FlatState m G :=
  WithLp.toLp 2 fun j => originalVelocity (flatNeuron z) j.1 j.2

omit [DecidableEq G] [Mul G] in
private theorem smooth_coord (i : Fin m) (j : Fin 3 × G) :
    ContDiff ℝ 1 (fun z : FlatState m G => z (i,j)) :=
  (PiLp.proj (𝕜 := ℝ) 2 (β := fun _ : Fin m × (Fin 3 × G) => ℝ) (i,j)).contDiff

omit [DecidableEq G] [Mul G] in
theorem smooth_logit (a b c : G) :
    ContDiff ℝ 1 (fun z : FlatState m G => logit (flatNeuron z) a b c) := by
  simp only [logit_exact,flatNeuron]
  exact ContDiff.sum (fun i _ => (((smooth_coord i (0,a)).add
    (smooth_coord i (1,b))).pow 2).mul (smooth_coord i (2,c)))

theorem smooth_prob (a b c : G) :
    ContDiff ℝ 1 (fun z : FlatState m G => scoreProb (flatNeuron z) a b c) := by
  unfold scoreProb
  apply (smooth_logit a b c).exp.div (ContDiff.sum (fun d _ => (smooth_logit a b d).exp))
  intro z
  exact ne_of_gt (Finset.sum_pos (fun d _ => Real.exp_pos _) ⟨c,Finset.mem_univ c⟩)

private theorem smooth_gradient (i : Fin m) (a b c : G) (j : Fin 3 × G) :
    ContDiff ℝ 1 (fun z : FlatState m G => packedMarginGradient (packedNeuron (flatNeuron z) i) a b c j) := by
  have X := (smooth_coord (G := G) i (0,a)).add (smooth_coord i (1,b))
  have Y := (smooth_coord (G := G) i (2,a*b)).sub (smooth_coord i (2,c))
  have P := ((contDiff_const (c := (2:ℝ))).mul X).mul Y
  have Q := X.pow 2
  simp only [packedMarginGradient,packedX,packedY,flat_pack_coord,PiLp.add_apply,
    EuclideanSpace.single,PiLp.single_apply]
  split_ifs <;> first
    | exact (((P.add P).add Q).add Q.neg)
    | fun_prop

/-- The actual Eq. (2.2) field is C¹ on the entire packed finite-dimensional
space, with no lower bound on the radius and no sample assumptions. -/
theorem original_flat_velocity_contDiff :
    ContDiff ℝ 1 (flatOriginalVelocity : FlatState m G → FlatState m G) := by
  apply (contDiff_piLp 2).2
  rintro ⟨i,j⟩
  change ContDiff ℝ 1 (fun z : FlatState m G => originalVelocity (flatNeuron z) i j)
  change ContDiff ℝ 1 (fun z : FlatState m G =>
    ((Fintype.card G : ℝ)^2)⁻¹ *
      (PiLp.proj (𝕜:=ℝ) 2 (β:=fun _ : Fin 3 × G => ℝ) j)
        (∑ a : G, ∑ b : G, ∑ c ∈ Finset.univ.erase (a*b),
          scoreProb (flatNeuron z) a b c •
            packedMarginGradient (packedNeuron (flatNeuron z) i) a b c))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact contDiff_const.mul (ContDiff.sum (fun a _ => ContDiff.sum (fun b _ =>
    ContDiff.sum (fun c _ => (smooth_prob a b c).mul (smooth_gradient i a b c j)))))

#print axioms flat_pack_coord
#print axioms original_flat_velocity_contDiff
end
end MAIS.O53
