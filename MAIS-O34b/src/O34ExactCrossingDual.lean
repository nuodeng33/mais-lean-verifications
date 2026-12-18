import O34FiniteQuadraticDescent
import Mathlib.Analysis.Convex.Topology
namespace O34
noncomputable section

local instance : Fintype Profile := by
  classical
  exact ⟨{.hard0,.hard1,.idle,.flip},by intro p; cases p <;> simp⟩

private theorem crossing_stationary_profiles (g : Bool → Bool → ℝ) (q : PairParams)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ (p t : ℝ), 0 < p ∧ p < 1 ∧ 0 ≤ t ∧
      (∀ i j, crossLinear p (point g q i j) ≤ t) ∧
      t ∈ overlap '' convexHull ℝ (profilePairs g q) := by
  classical
  let S : Finset (Profile × Profile) := Finset.univ
  have hS : S.Nonempty := ⟨(.hard0,.hard0),Finset.mem_univ _⟩
  let z := fun i : Profile × Profile => point g q i.1 i.2
  obtain ⟨p,hp,hmin⟩ := crossing_exists_min S hS z
  let t := S.sup' hS (fun i => crossLinear p (z i))
  have hupper (i : Profile × Profile) : crossLinear p (z i) ≤ t := by
    have hi : i ∈ S := Finset.mem_univ i
    exact Finset.le_sup' (fun j => crossLinear p (z j)) hi
  have hw (x y : Bool) : crossLinear p (g x y,g x y) ≤ t := by
    cases x <;> cases y
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard0,.hard0)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard0,.hard1)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard1,.hard0)
    · simpa [z,point,forward,reverse,response,rootWeight] using hupper (.hard1,.hard1)
  have ht : 0 ≤ t := by
    by_cases H : p^2 ≤ (1-p)^2
    · obtain ⟨x,y,hxy⟩ := hplus
      have hh := hw x y
      rw [crossLinear_apply] at hh
      exact (show 0 ≤ (1-p)^2*g x y - p^2*g x y by
        nlinarith only [mul_nonneg (sub_nonneg.mpr H) hxy.le]).trans hh
    · obtain ⟨x,y,hxy⟩ := hminus
      have hh := hw x y
      rw [crossLinear_apply] at hh
      exact (show 0 ≤ (1-p)^2*g x y - p^2*g x y by
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (lt_of_not_ge H).le) hxy.le]).trans hh
  have hp0 := hp.1
  have hp1 := hp.2
  have roomR (h : p < 1) : ∃ η > 0, ∀ d, 0 < d → d < η → p+1*d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨1-p,by linarith,?_⟩
    intro d hd hh
    exact ⟨by linarith,by linarith⟩
  have roomL (h : 0 < p) : ∃ η > 0, ∀ d, 0 < d → d < η → p+(-1)*d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨p,h,?_⟩
    intro d hd hh
    exact ⟨by linarith,by linarith⟩
  have actR (h : p < 1) := no_strict_step_at_cross_min S hS z p 1 t
    (fun i _ => hupper i) hmin (roomR h)
  have actL (h : 0 < p) := no_strict_step_at_cross_min S hS z p (-1) t
    (fun i _ => hupper i) hmin (roomL h)
  have h0 : 0 < p := by
    by_contra! hn
    have ep : p = 0 := le_antisymm hn hp0
    obtain ⟨i,_,hi,hs⟩ := actR (by linarith)
    obtain ⟨x,y,hxy⟩ := hplus
    have hh := hw x y
    rw [ep] at hi hs hh
    simp at hi hs hh
    linarith
  have h1 : p < 1 := by
    by_contra! hn
    have ep : p = 1 := le_antisymm hp1 hn
    obtain ⟨i,_,hi,hs⟩ := actL (by linarith)
    obtain ⟨x,y,hxy⟩ := hminus
    have hh := hw x y
    rw [ep] at hi hs hh
    simp at hi hs hh
    linarith
  obtain ⟨i,_,hi,his⟩ := actR h1
  obtain ⟨j,_,hj,hjs⟩ := actL h0
  refine ⟨p,t,h0,h1,ht,fun i j => hupper (i,j),?_⟩
  exact active_profile_stationary_realizes_cost g q i j h0 h1 ht
    (by linarith) (by linarith) hi hj

private theorem overlap_swap (z : ℝ×ℝ) : overlap z.swap = overlap z := by
  simp only [overlap,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm z.2 z.1, add_comm |z.2| |z.1|]

def mirror (q : PairParams) : PairParams := ⟨q.b,q.a,q.v,q.u⟩
def flipTable (g : Bool → Bool → ℝ) : Bool → Bool → ℝ := fun x y => g y x

theorem mirror_point (g : Bool → Bool → ℝ) (q : PairParams) (i j : Profile) :
    point (flipTable g) (mirror q) i j = (point g q j i).swap := by
  rfl

private theorem mirror_pairs (g : Bool → Bool → ℝ) (q : PairParams) :
    profilePairs (flipTable g) (mirror q) = Prod.swap '' profilePairs g q := by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨point g q j i,⟨(j,i),rfl⟩,(mirror_point g q i j).symm⟩
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨(j,i),mirror_point g q j i⟩

private theorem mirror_cost_image (g : Bool → Bool → ℝ) (q : PairParams) :
    overlap '' convexHull ℝ (profilePairs (flipTable g) (mirror q)) =
      overlap '' convexHull ℝ (profilePairs g q) := by
  let E := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  have he : (E : (ℝ×ℝ) → (ℝ×ℝ)) = Prod.swap := rfl
  rw [mirror_pairs,← he,← E.image_convexHull,Set.image_image]
  congr 1
  funext z
  exact overlap_swap z

private theorem bounded_overlap_hull (g : Bool → Bool → ℝ) (q : PairParams) :
    BddAbove (overlap '' convexHull ℝ (profilePairs g q)) := by
  have hc : IsCompact (convexHull ℝ (profilePairs g q)) :=
    (Set.finite_range _).isCompact_convexHull
  have hB : BddAbove ((fun z : ℝ×ℝ => |z.1|) '' convexHull ℝ (profilePairs g q)) :=
    (hc.image continuous_fst.abs).bddAbove
  obtain ⟨B,hB⟩ := hB
  refine ⟨B,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine le_trans ?_ (hB ⟨z,hz,rfl⟩)
  unfold overlap
  split
  · exact abs_nonneg _
  · rename_i h
    have ha : z.1 ≠ 0 := fun e => h (by simp [e])
    have hs : 0 < |z.1|+|z.2| := add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg _)
    rw [abs_mul]
    apply (div_le_iff₀ hs).2
    nlinarith only [sq_nonneg |z.1|]

/-- Both orientations, exactly the 32 constraints, for this original
profile model under its common positive/negative hard configurations. -/
theorem regret_epigraph_iff (g : Bool → Bool → ℝ) (q : PairParams) (δ : ℝ) (hδ : 0 ≤ δ)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    regretD g q ≤ δ ↔ ∃ pPlus ∈ Set.Icc (0:ℝ) 1, ∃ pMinus ∈ Set.Icc (0:ℝ) 1,
      CrossEpigraph g q pPlus pMinus δ := by
  constructor
  · intro hD
    obtain ⟨p,t,hp0,hp1,_,hp,ht⟩ := crossing_stationary_profiles g q hplus hminus
    obtain ⟨x,y,hxy⟩ := hplus
    obtain ⟨u,v,huv⟩ := hminus
    obtain ⟨r,w,hr0,hr1,_,hr,hw⟩ := crossing_stationary_profiles (flipTable g) (mirror q)
      ⟨y,x,hxy⟩ ⟨v,u,huv⟩
    rw [mirror_cost_image] at hw
    have ht' : t ≤ δ := (le_csSup (bounded_overlap_hull g q) ht).trans hD
    have hw' : w ≤ δ := (le_csSup (bounded_overlap_hull g q) hw).trans hD
    refine ⟨p,⟨hp0.le,hp1.le⟩,r,⟨hr0.le,hr1.le⟩,?_⟩
    intro i j
    refine ⟨(hp i j).trans ht',?_⟩
    have hh := hr j i
    rw [mirror_point] at hh
    exact hh.trans hw'
  · rintro ⟨p,_,r,_,H⟩
    exact regretD_le_of_cross_epigraph g q p r δ hδ H

#print axioms regret_epigraph_iff
end
end O34
