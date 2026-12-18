import O34SixLocalLP
namespace O34
noncomputable section

def forwardQuadratic (g : Bool → Bool → ℝ) (h : Fin 3 → ℝ)
    (ij : Profile × Profile) : ℝ :=
  profDerivative ij.1 * profDerivative ij.2 *
    ((g true true-g true false)*h 2-(g false true-g false false)*h 1)*h 0

theorem forward_taylor_exact (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (h : Fin 3 → ℝ) (d : ℝ) (i j : Profile) :
    forward g (a+d*h 0) (fun x => b x+d*(if x then h 2 else h 1)) i j =
      forward g a b i j+d*forwardJac g a b h (i,j)+d^2*forwardQuadratic g h (i,j) := by
  cases i <;> cases j <;> simp [forward,rootWeight,response,forwardJac,forwardQuadratic,profDerivative] <;> ring

#print axioms forward_taylor_exact
end
end O34
