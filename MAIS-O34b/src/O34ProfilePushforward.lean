import O34OriginalPropositions

namespace O34
open scoped BigOperators
noncomputable section

def profileAction : Profile → Bool → Bool
  | .hard0, _ => false
  | .hard1, _ => true
  | .idle, x => x
  | .flip, x => !x

def bitMass (a : ℝ) (x : Bool) : ℝ := if x then a else 1-a

def pushedMass (a : ℝ) (i : Profile) (out : Bool) : ℝ :=
  ∑ raw : Bool, if profileAction i raw=out then bitMass a raw else 0

theorem exact_profile_pushforward (a : ℝ) (i : Profile) (out : Bool) :
    pushedMass a i out=bitMass (rootWeight a i) out := by
  cases i <;> cases out <;> simp [pushedMass,profileAction,bitMass,rootWeight,Fintype.sum_bool] <;> ring

def forwardProfileExpectation (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ)
    (i j : Profile) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, pushedMass a i x * pushedMass (b x) j y * g x y

def reverseProfileExpectation (g : Bool → Bool → ℝ) (b : ℝ) (a : Bool → ℝ)
    (i j : Profile) : ℝ :=
  ∑ y : Bool, ∑ x : Bool, pushedMass b j y * pushedMass (a y) i x * g x y

/-- Proposition 3.1: equations (1)/(2) from the actual pushforwards, not
a different flip convention or a separately assumed profile formula. -/
theorem original_sixteen_pushforward_values (g : Bool → Bool → ℝ)
    (a b : ℝ) (u v : Bool → ℝ) (i j : Profile) :
    forwardProfileExpectation g a u i j = forward g a u i j ∧
    reverseProfileExpectation g b v i j = reverse g b v i j := by
  cases i <;> cases j <;> constructor <;>
    simp [forwardProfileExpectation, reverseProfileExpectation,exact_profile_pushforward,bitMass,
      Fintype.sum_bool,forward,reverse,rootWeight,response] <;> ring

theorem original_one_constant_coordinates (g : Bool → Bool → ℝ) (a b : ℝ)
    (u v : Bool → ℝ) (x y : Bool) :
    forward g a u .idle (hard y)=g false y+a*colGap g y ∧
    forward g a u (hard x) .idle=g x false+u x*rowGap g x ∧
    reverse g b v .idle (hard y)=g false y+v y*colGap g y ∧
    reverse g b v (hard x) .idle=g x false+b*rowGap g x := by
  cases x <;> cases y <;> simp [forward,reverse,hard,rootWeight,response,rowGap,colGap] <;>
    constructor <;> ring

#print axioms exact_profile_pushforward
#print axioms original_sixteen_pushforward_values
#print axioms original_one_constant_coordinates
end
end O34
