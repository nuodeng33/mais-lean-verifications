import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
namespace O34
inductive Profile | hard0 | hard1 | idle | flip

def swapIF : Profile → Profile
  | .idle => .flip
  | .flip => .idle
  | p => p

def rootWeight (a : ℝ) : Profile → ℝ
  | .hard0 => 0 | .hard1 => 1 | .idle => a | .flip => 1-a

def response (g0 g1 b : ℝ) : Profile → ℝ
  | .hard0 => g0 | .hard1 => g1
  | .idle => g0+b*(g1-g0) | .flip => g1-b*(g1-g0)

def forward (g : Bool → Bool → ℝ) (a : ℝ) (b : Bool → ℝ) (α β : Profile) : ℝ :=
  (1-rootWeight a α)*response (g false false) (g false true) (b false) β +
    rootWeight a α*response (g true false) (g true true) (b true) β

def reverse (g : Bool → Bool → ℝ) (b : ℝ) (a : Bool → ℝ) (α β : Profile) : ℝ :=
  (1-rootWeight b β)*response (g false false) (g true false) (a false) α +
    rootWeight b β*response (g false true) (g true true) (a true) α

@[simp] theorem root_complement (a : ℝ) (p : Profile) :
    rootWeight (1-a) p = rootWeight a (swapIF p) := by
  cases p <;> simp [rootWeight,swapIF] <;> ring

@[simp] theorem response_complement (g0 g1 b : ℝ) (p : Profile) :
    response g0 g1 (1-b) p = response g0 g1 b (swapIF p) := by
  cases p <;> simp [response,swapIF] <;> ring

theorem thm107_x_pair (g : Bool → Bool → ℝ) (a b : ℝ) (u v : Bool → ℝ)
    (α β : Profile) :
    (forward g (1-a) u α β, reverse g b (fun y => 1-v y) α β) =
      (forward g a u (swapIF α) β, reverse g b v (swapIF α) β) := by
  simp [forward,reverse]

theorem thm107_y_pair (g : Bool → Bool → ℝ) (a b : ℝ) (u v : Bool → ℝ)
    (α β : Profile) :
    (forward g a (fun x => 1-u x) α β, reverse g (1-b) v α β) =
      (forward g a u α (swapIF β), reverse g b v α (swapIF β)) := by
  simp [forward,reverse]

@[simp] theorem swapIF_invol (p : Profile) : swapIF (swapIF p) = p := by cases p <;> rfl

theorem pair_range_eq_x (g : Bool → Bool → ℝ) (a b : ℝ) (u v : Bool → ℝ) :
    Set.range (fun p : Profile × Profile =>
      (forward g (1-a) u p.1 p.2, reverse g b (fun y => 1-v y) p.1 p.2)) =
    Set.range (fun p : Profile × Profile => (forward g a u p.1 p.2, reverse g b v p.1 p.2)) := by
  ext z
  constructor
  · rintro ⟨⟨α,β⟩,rfl⟩
    exact ⟨(swapIF α,β),(thm107_x_pair g a b u v α β).symm⟩
  · rintro ⟨⟨α,β⟩,rfl⟩
    exact ⟨(swapIF α,β),by simpa using thm107_x_pair g a b u v (swapIF α) β⟩

theorem pair_range_eq_y (g : Bool → Bool → ℝ) (a b : ℝ) (u v : Bool → ℝ) :
    Set.range (fun p : Profile × Profile =>
      (forward g a (fun x => 1-u x) p.1 p.2, reverse g (1-b) v p.1 p.2)) =
    Set.range (fun p : Profile × Profile => (forward g a u p.1 p.2, reverse g b v p.1 p.2)) := by
  ext z
  constructor
  · rintro ⟨⟨α,β⟩,rfl⟩
    exact ⟨(α,swapIF β),(thm107_y_pair g a b u v α β).symm⟩
  · rintro ⟨⟨α,β⟩,rfl⟩
    exact ⟨(α,swapIF β),by simpa using thm107_y_pair g a b u v α (swapIF β)⟩

#print axioms pair_range_eq_x
#print axioms pair_range_eq_y
end O34
