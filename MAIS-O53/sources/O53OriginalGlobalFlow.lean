import O53OriginalFiniteFlowExists
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Metric Filter
open scoped BigOperators Topology
namespace MAIS.O53
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G] [Group G] {m : ℕ}

def packFlat (θ : Fin m → Neuron G) : FlatState m G :=
  WithLp.toLp 2 fun j => packedNeuron θ j.1 j.2

omit [Fintype G] [DecidableEq G] [Group G] in
theorem pack_flat_roundtrip (z : FlatState m G) : packFlat (flatNeuron z) = z := by
  ext j
  exact flat_pack_coord z j.1 j.2

omit [Fintype G] [DecidableEq G] [Group G] in
theorem flat_neuron_roundtrip (θ : Fin m → Neuron G) : flatNeuron (packFlat θ) = θ := by
  funext i
  cases h : θ i
  simp [flatNeuron, packFlat, packedNeuron, embedRawTriple, h]

theorem flat_derivative_of_blocks (θ : ℝ → Fin m → Neuron G) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => packedNeuron (θ s) i) (originalVelocity (θ t) i) t) :
    HasDerivAt (fun s => packFlat (θ s)) (flatOriginalVelocity (packFlat (θ t))) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × (Fin 3 × G) => ℝ)
  have D : HasDerivAt (fun s (j : Fin m × (Fin 3 × G)) => packedNeuron (θ s) j.1 j.2)
      (fun (j : Fin m × (Fin 3 × G)) => originalVelocity (θ t) j.1 j.2) t := by
    apply hasDerivAt_pi.2
    intro j
    exact (PiLp.proj (𝕜 := ℝ) 2 (β := fun _ : Fin 3 × G => ℝ) j.2).hasFDerivAt.comp_hasDerivAt t (hf j.1)
  unfold flatOriginalVelocity
  rw [flat_neuron_roundtrip]
  simpa [e,packFlat,flatOriginalVelocity,flat_neuron_roundtrip, Function.comp_def] using
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t D

theorem flat_window (x : FlatState m G) (T : ℝ) (hT : 0 ≤ T)
    (hG : 1 < Fintype.card G) :
    ∃ z : ℝ → FlatState m G, z 0 = x ∧
      ∀ t ∈ Icc 0 T, HasDerivAt z (flatOriginalVelocity (z t)) t := by
  obtain ⟨θ,h0,h⟩ := original_flow_exists_on_window x T hT hG
  exact ⟨fun s => packFlat (θ s),by simp [h0,pack_flat_roundtrip],
    fun t ht => flat_derivative_of_blocks θ t (h t ht)⟩

theorem flat_window_unique (f g : ℝ → FlatState m G) (a b : ℝ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (flatOriginalVelocity (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (flatOriginalVelocity (g t)) t)
    (same : f a = g a ∨ f b = g b) : EqOn f g (Icc a b) := by
  have cf := HasDerivAt.continuousOn hf
  have cg := HasDerivAt.continuousOn hg
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn cf
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn cg
  let s := closedBall (0 : FlatState m G) (max A B)
  obtain ⟨K,L⟩ := (original_flat_velocity_contDiff (G:=G) (m:=m)).contDiffOn (s:=s)
    |>.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 _) (isCompact_closedBall 0 _)
  have fs (t : ℝ) (ht : t ∈ Icc a b) : f t ∈ s := by
    simpa [s,mem_closedBall,dist_zero_right] using (hA t ht).trans (le_max_left A B)
  have gs (t : ℝ) (ht : t ∈ Icc a b) : g t ∈ s := by
    simpa [s,mem_closedBall,dist_zero_right] using (hB t ht).trans (le_max_right A B)
  rcases same with left | right
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => flatOriginalVelocity)
      (s := fun _ => s) (fun _ _ => L) cf
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => fs t (Ico_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => gs t (Ico_subset_Icc_self ht)) left
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => flatOriginalVelocity)
      (s := fun _ => s) (fun _ _ => L) cf
      (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => fs t (Ioc_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => gs t (Ioc_subset_Icc_self ht)) right

/-- One exact trajectory on the whole training half-line, rather than a
fresh choice of trajectory when the observation horizon changes. -/
theorem original_flat_global_flow (x : FlatState m G) (hG : 1 < Fintype.card G) :
    ∃ z : ℝ → FlatState m G, z 0 = x ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt z (flatOriginalVelocity (z t)) (Ici 0) t := by
  choose f h0 hd using fun n : ℕ => flat_window x n (by positivity) hG
  have agree (n j : ℕ) (y : ℝ) (hy : y ∈ Icc 0 (n:ℝ)) (hy' : y ∈ Icc 0 (j:ℝ)) :
      f n y = f j y := by
    have h : y ∈ Icc 0 (min (n:ℝ) (j:ℝ)) := ⟨hy.1,le_min hy.2 hy'.2⟩
    refine flat_window_unique (f n) (f j) 0 _ ?_ ?_ (Or.inl ((h0 n).trans (h0 j).symm)) h
    · exact fun u hu => hd n u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
    · exact fun u hu => hd j u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩
  let z := fun t : ℝ => f (⌈t⌉₊+1) t
  refine ⟨z,h0 _,fun t ht => ?_⟩
  let N := ⌈t⌉₊+1
  have tn : t < (N:ℝ) := by
    dsimp [N]; push_cast
    linarith [Nat.le_ceil t]
  have Eq : f N =ᶠ[𝓝[Ici (0:ℝ)] t] z := by
    have I : Iio (N:ℝ) ∈ 𝓝[Ici (0:ℝ)] t := nhdsWithin_le_nhds (Iio_mem_nhds tn)
    filter_upwards [I,self_mem_nhdsWithin] with s hs hs0
    exact agree N (⌈s⌉₊+1) s ⟨hs0,le_of_lt hs⟩
      ⟨hs0,by push_cast; linarith [Nat.le_ceil s]⟩
  have hj : HasDerivWithinAt (f N) (flatOriginalVelocity (f N t)) (Ici 0) t :=
    (hd N t ⟨ht,tn.le⟩).hasDerivWithinAt
  have E0 : f N t = z t := Eq.eq_of_nhdsWithin ht
  exact (hj.congr_of_eventuallyEq Eq.symm E0.symm).congr_deriv (congrArg flatOriginalVelocity E0)

#print axioms original_flat_global_flow
end
end MAIS.O53
