import O53PhysicalPurityNeighborhood
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

variable {G : Type*} [Group G] [Fintype G] {d : ℕ}

def gaussianChannel (v : ℝ≥0) : Measure (G → ℝ) :=
  Measure.pi fun _ : G => gaussianReal 0 v

def originalIndependentGaussianTriple (v : ℝ≥0) : Measure (RawTriple G) :=
  (gaussianChannel (G:=G) v).prod
    ((gaussianChannel (G:=G) v).prod (gaussianChannel (G:=G) v))

private theorem gaussian_scalar_open_positive (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  exact fun z => (IsOpen.measure_pos (volume : Measure ℝ) hU hne).ne'
    (gaussianReal_absolutelyContinuous' 0 hv z)

theorem original_independent_gaussian_triple_open_positive (v : ℝ≥0) (hv : v ≠ 0) :
    (originalIndependentGaussianTriple (G:=G) v).IsOpenPosMeasure := by
  letI : (gaussianReal 0 v).IsOpenPosMeasure := gaussian_scalar_open_positive v hv
  let μ := gaussianChannel (G:=G) v
  letI : μ.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : G => gaussianReal 0 v)
  letI : IsProbabilityMeasure μ := by
    dsimp only [μ,gaussianChannel]
    infer_instance
  letI : (μ.prod μ).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  letI : IsProbabilityMeasure (μ.prod μ) := by infer_instance
  change (μ.prod (μ.prod μ)).IsOpenPosMeasure
  exact Measure.prod.instIsOpenPosMeasure

theorem trace_purity_neighborhood_has_positive_gaussian_core
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    [Representation.IsIrreducible (originalRealMatrixRep ρ)] (hρ : ∃ g, ρ g ≠ ρ 1)
    (A : ℝ) (e : TraceIndex d) (δ : ℝ) (hδ : 0 < δ) (v : ℝ≥0) (hv : v ≠ 0)
    (hn : 0 < totalEnergy (traceChannel ρ A e 0) (traceChannel ρ A e 1) (traceChannel ρ A e 2)) :
    let U := asPhysical (originalRealCoeffSpan ρ)
    let p : RawTriple G := (traceChannel ρ A e 0,traceChannel ρ A e 1,traceChannel ρ A e 2)
    ∃ ε > 0, 0 < originalIndependentGaussianTriple v (Metric.ball p ε) ∧
      ∀ (q r : RawTriple G), q ∈ Metric.ball p ε → dist r q ≤ ε → paperPure U δ r.1 r.2.1 r.2.2 := by
  intro U p
  obtain ⟨R,hR,M⟩ := nondead_trace_neuron_has_actual_open_purity_neighborhood ρ hρ A e δ hδ hn
  let ε := R/2
  have epos : 0 < ε := half_pos hR
  letI := original_independent_gaussian_triple_open_positive (G:=G) v hv
  refine ⟨ε,epos,IsOpen.measure_pos (originalIndependentGaussianTriple v)
    Metric.isOpen_ball ⟨p,Metric.mem_ball_self epos⟩,?_⟩
  intro q r hq hr
  apply M
  have T := dist_triangle r q p
  have Q := Metric.mem_ball.mp hq
  dsimp [ε] at hr Q
  linarith

#print axioms original_independent_gaussian_triple_open_positive
#print axioms trace_purity_neighborhood_has_positive_gaussian_core
end
end MAIS.O53
