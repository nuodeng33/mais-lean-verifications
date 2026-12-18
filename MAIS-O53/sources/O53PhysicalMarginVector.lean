import O53ActualSoftmaxResidual
import O53PhysicalMovementRoom
open scoped BigOperators RealInnerProductSpace
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

def packedX (z : JointPhysicalRaw G) (a b : G) : ℝ :=
  z ((0:Fin 3),a) + z ((1:Fin 3),b)
def packedY (z : JointPhysicalRaw G) (a b c : G) : ℝ :=
  z ((2:Fin 3),a*b) - z ((2:Fin 3),c)

def packedMarginGradient (z : JointPhysicalRaw G) (a b c : G) : JointPhysicalRaw G :=
  let x := packedX z a b
  let y := packedY z a b c
  EuclideanSpace.single ((0:Fin 3),a) (2*x*y) +
  EuclideanSpace.single ((1:Fin 3),b) (2*x*y) +
  EuclideanSpace.single ((2:Fin 3),a*b) (x^2) +
  EuclideanSpace.single ((2:Fin 3),c) (-(x^2))

theorem packed_margin_gradient_pairing (z v : JointPhysicalRaw G) (a b c : G) :
    @inner ℝ _ _ (packedMarginGradient z a b c) v =
      (2 * packedX z a b * packedY z a b c) * packedX v a b
        + (packedX z a b)^2 * packedY v a b c := by
  simp only [packedMarginGradient,inner_add_left,EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, packedX, packedY]
  ring

private theorem norm_sq_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (x y z w : ℝ) :
    ‖EuclideanSpace.single i x + EuclideanSpace.single j y +
      EuclideanSpace.single k z + EuclideanSpace.single l w‖^2 = x^2+y^2+z^2+w^2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  simp [inner_add_left, EuclideanSpace.inner_single_left,ij,ik,il,jk,jl,kl,sq_abs]

theorem packed_margin_grad_norm_sq (z : JointPhysicalRaw G) (a b c : G)
    (hc : a*b ≠ c) :
    ‖packedMarginGradient z a b c‖^2 = gradSq (packedX z a b) (packedY z a b c) := by
  unfold packedMarginGradient gradSq
  apply norm_sq_four <;> simp [hc]

theorem packed_margin_grad_norm_bound (z : JointPhysicalRaw G) (a b c : G)
    (hc : a*b ≠ c) : ‖packedMarginGradient z a b c‖ ≤ 4*‖z‖^2 := by
  let i : Fin 3 × G := (0,a)
  let j : Fin 3 × G := (1,b)
  let k : Fin 3 × G := (2,a*b)
  let l : Fin 3 × G := (2,c)
  have hset : z i ^ 2 + z j ^ 2 + z k ^ 2 + z l ^ 2 ≤ ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have H := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j,k,l} : Finset (Fin 3 × G)))
      (f := fun q => z q ^ 2) (by intros; positivity)
    simpa [i,j,k,l,hc,add_assoc] using H
  have hp : (packedX z a b)^2 + (packedY z a b c)^2 ≤ 2*‖z‖^2 := by
    unfold packedX packedY
    nlinarith only [hset, sq_nonneg (z i - z j), sq_nonneg (z k + z l)]
  have hsq := gradSq_upper _ _ _ hp
  rw [← packed_margin_grad_norm_sq z a b c hc] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hsq, sq_nonneg (‖z‖^2)]

#print axioms packed_margin_gradient_pairing
#print axioms packed_margin_grad_norm_bound
end
end MAIS.O53
