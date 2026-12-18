import O53NontrivialOrbitEndpoint
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MAIS.O53
open Matrix
open scoped BigOperators
noncomputable section

variable {G : Type*} [Group G] {d : ℕ}
abbrev TraceIndex (d : ℕ) := Bool × (Fin d × Fin d × Fin d)

/-- Explicit two signs and three matrix indices for a real trace network. -/
def traceChannel (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (A : ℝ)
    (e : TraceIndex d) (s : Fin 3) (g : G) : ℝ :=
  if s = 0 then ρ g e.2.1 e.2.2.1
  else if s = 1 then (if e.1 then -1 else 1) * ρ g e.2.2.1 e.2.2.2
  else (if e.1 then -1 else 1) * (A / 4) * ρ g e.2.1 e.2.2.2

theorem traceIndex_card : Fintype.card (TraceIndex d) = 2 * d^3 := by
  simp [TraceIndex, pow_succ, Nat.mul_assoc]

theorem traceChannel_in_original_coefficients
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (A : ℝ) (e : TraceIndex d) (s : Fin 3) :
    traceChannel ρ A e s ∈ originalRealCoeffSpan ρ := by
  have coeff (i j : Fin d) : (fun g => ρ g i j) ∈ originalRealCoeffSpan ρ :=
    Submodule.subset_span ⟨(i,j),rfl⟩
  by_cases h0 : s = 0
  · have C : traceChannel ρ A e s = (fun g => ρ g e.2.1 e.2.2.1) := by
      funext g
      simp [traceChannel,h0]
    rw [C]
    exact coeff e.2.1 e.2.2.1
  by_cases h1 : s = 1
  · let k := if e.1 then (-1 : ℝ) else 1
    have C : traceChannel ρ A e s = k • (fun g => ρ g e.2.2.1 e.2.2.2) := by
      funext g
      simp [traceChannel,h1,k,Pi.smul_apply,smul_eq_mul]
    rw [C]
    exact (originalRealCoeffSpan ρ).smul_mem k (coeff e.2.2.1 e.2.2.2)
  · let k := (if e.1 then (-1 : ℝ) else 1) * (A/4)
    have C : traceChannel ρ A e s = k • (fun g => ρ g e.2.1 e.2.2.2) := by
      funext g
      simp [traceChannel,h0,h1,k,Pi.smul_apply,smul_eq_mul]
    rw [C]
    exact (originalRealCoeffSpan ρ).smul_mem k (coeff e.2.1 e.2.2.2)

theorem traceChannels_share_same_selected_nontrivial_orbit [NeZero d]
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)]
    (hρ : ∃ g, ρ g ≠ ρ 1) :
    ∃ W : Subrepresentation (originalComplexMatrixRep ρ),
      IsSimpleOrder (Subrepresentation (restrictedOrbitAction ρ W)) ∧
      (∃ g, restrictedOrbitAction ρ W g ≠ restrictedOrbitAction ρ W 1) ∧
      ∀ A e s, traceChannel ρ A e s ∈ orbitRealCoeffSpan (restrictedOrbitAction ρ W) := by
  obtain ⟨W,_,hs,hn,E⟩ := original_select_nontrivial_simple_complex_orbit ρ hρ
  exact ⟨W,hs,hn,fun A e s => E ▸ traceChannel_in_original_coefficients ρ A e s⟩

private def tripleLogit (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (A : ℝ)
    (e : TraceIndex d) (a b c : G) : ℝ :=
  ((traceChannel ρ A e 0 a) + (traceChannel ρ A e 1 b))^2 * traceChannel ρ A e 2 c

theorem paired_trace_logit (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (i j k : Fin d) (a b c : G) :
    tripleLogit ρ A (false,i,j,k) a b c + tripleLogit ρ A (true,i,j,k) a b c =
      A * (ρ a i j * ρ b j k * ρ c i k) := by
  simp [tripleLogit, traceChannel]
  ring

/-- The explicit width-2d³ quadratic network has the prescribed trace logits
under the real inverse-transpose property; no assumption of simple complexification. -/
theorem trace_network_logits (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (horth : ∀ c : G, ρ c⁻¹ = (ρ c)ᵀ)
    (A : ℝ) (a b c : G) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (tripleLogit ρ A (false,i,j,k) a b c + tripleLogit ρ A (true,i,j,k) a b c)) =
      A * Matrix.trace (ρ (a*b*c⁻¹)) := by
  simp_rw [paired_trace_logit]
  rw [map_mul, map_mul, horth, Matrix.trace]
  simp only [Matrix.mul_apply, Matrix.diag_apply,Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]

#print axioms traceIndex_card
#print axioms traceChannel_in_original_coefficients
#print axioms traceChannels_share_same_selected_nontrivial_orbit
#print axioms paired_trace_logit
#print axioms trace_network_logits
end
end MAIS.O53
