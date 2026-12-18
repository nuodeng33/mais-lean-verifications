import O53GaussianStandardization
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

namespace MAIS.O53
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def coreIndicator (S : Set X) : X → ℝ := S.indicator (fun _ => 1)
def coreHitCount (S : Set X) (m : ℕ) : (Fin m → X) → ℝ :=
  ∑ i : Fin m, fun x => coreIndicator S (x i)
abbrev independentSamples (m : ℕ) := Measure.pi (fun _ : Fin m => μ)

private theorem hitMemLp {S : Set X} (hS : MeasurableSet S) :
    MemLp (coreIndicator S) 2 μ :=
  memLp_indicator_const 2 hS.nullMeasurableSet (1:ℝ) (Or.inr (measure_ne_top μ S))

theorem independent_core_count_moments {S : Set X} (hS : MeasurableSet S) (m : ℕ) :
    let p := μ.real S
    (∫ x, coreHitCount S m x ∂independentSamples μ m) = m*p ∧
      variance (coreHitCount S m) (independentSamples μ m) = m*p*(1-p) := by
  intro p
  have hL := hitMemLp μ hS
  have mean : (∫ x, coreIndicator S x ∂μ) = p := integral_indicator_one hS
  have sq (x : X) : coreIndicator S x ^ 2 = coreIndicator S x := by
    by_cases H : x ∈ S <;> simp [coreIndicator,H]
  have single : variance (coreIndicator S) μ = p*(1-p) := by
    rw [variance_eq_sub hL]
    change (∫ x, coreIndicator S x ^ 2 ∂μ) - (∫ x, coreIndicator S x ∂μ)^2 = _
    simp_rw [sq]
    rw [mean]
    ring
  constructor
  · unfold coreHitCount
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · have each (i : Fin m) : (∫ x : Fin m → X, coreIndicator S (x i) ∂independentSamples μ m) = p :=
        (integral_comp_eval (μ:=fun _ : Fin m => μ) (i:=i) hL.aestronglyMeasurable).trans mean
      simp_rw [each]
      simp
    · intro i hi
      exact integrable_comp_eval (μ:=fun _ : Fin m => μ) (i:=i) (hL.integrable (by norm_num))
  · change variance (∑ i : Fin m, fun x : Fin m → X => coreIndicator S (x i))
      (independentSamples μ m) = _
    rw [variance_sum_pi (fun _ => hL)]
    simp_rw [single]
    push_cast
    simp [mul_assoc]

set_option maxHeartbeats 650000 in
theorem independent_core_count_shortfall_bound {S : Set X} (hS : MeasurableSet S)
    (m : ℕ) (hm : 0 < m) (hp : 0 < μ.real S) :
    (independentSamples μ m) {x | coreHitCount S m x < m * μ.real S / 2} ≤
      ENNReal.ofReal (4 * (1 - μ.real S) / (m * μ.real S)) := by
  let p := μ.real S
  let ν := independentSamples μ m
  have cpos : 0 < (m:ℝ)*p/2 := div_pos (mul_pos (by exact_mod_cast hm) hp) (by norm_num)
  have hL := hitMemLp μ hS
  have hsum : MemLp (coreHitCount S m) 2 ν := by
    change MemLp (∑ i : Fin m, fun x : Fin m → X => coreIndicator S (x i)) 2 ν
    apply memLp_finsetSum'
    intro i hi
    exact hL.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)
  obtain ⟨ME,V⟩ := independent_core_count_moments μ hS m
  have setInc : {x | coreHitCount S m x < m*p/2} ⊆
      {x | m*p/2 ≤ |coreHitCount S m x - ∫ y, coreHitCount S m y ∂ν|} := by
    intro x hx
    change coreHitCount S m x < m*p/2 at hx
    change m*p/2 ≤ |coreHitCount S m x - ∫ y, coreHitCount S m y ∂ν|
    rw [ME,abs_of_neg (by linarith)]
    linarith
  refine (measure_mono setInc).trans ?_
  have B := meas_ge_le_variance_div_sq hsum cpos
  rw [V] at B
  convert B using 2
  dsimp [p]
  have hM : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  <;> ring

#print axioms independent_core_count_moments
#print axioms independent_core_count_shortfall_bound
end
end MAIS.O53
