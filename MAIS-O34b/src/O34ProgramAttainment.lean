import O34MidpointProgram
namespace O34
noncomputable section
open Set

abbrev Seven := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def level (z : Seven) : ℝ := z.2.2.2.2.2.2
def programSet (g : Bool → Bool → ℝ) (l : ℝ) : Set Seven :=
  {z | Program g l z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 (level z)}

def baseBox (l : ℝ) : Set Seven :=
  Icc l (1-l) ×ˢ Icc l (1-l) ×ˢ Icc (3*l/2) (1-3*l/2) ×ˢ
    Icc (3*l/2) (1-3*l/2) ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 (1/2)

def leftForm (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) (z : Seven) : ℝ :=
  crossLinear z.2.2.2.2.1 (point g (midPair l z.1 z.2.1 z.2.2.1 z.2.2.2.1) i j)
def rightForm (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) (z : Seven) : ℝ :=
  crossLinear z.2.2.2.2.2.1 (point g (midPair l z.1 z.2.1 z.2.2.1 z.2.2.2.1) i j).swap

private theorem forms_continuous (g : Bool → Bool → ℝ) (l : ℝ) (i j : Profile) :
    Continuous (leftForm g l i j) ∧ Continuous (rightForm g l i j) := by
  change Continuous (fun z => leftForm g l i j z) ∧ Continuous (fun z => rightForm g l i j z)
  cases i <;> cases j <;> constructor <;>
    simp [leftForm,rightForm,point,forward,reverse,midPair,midTable,rootWeight,response] <;> fun_prop

theorem exact_program_compact (g : Bool → Bool → ℝ) (l : ℝ) :
    IsCompact (programSet g l) := by
  have Hb : IsCompact (baseBox l) := by
    unfold baseBox
    exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))
  have Hc : IsClosed {z : Seven | ∀ i j, leftForm g l i j z ≤ level z ∧
    rightForm g l i j z ≤ level z} := by
    have He : {z : Seven | ∀ i j, leftForm g l i j z ≤ level z ∧ rightForm g l i j z ≤ level z} =
        ⋂ i : Profile, ⋂ j : Profile, {z | leftForm g l i j z ≤ level z} ∩
          {z | rightForm g l i j z ≤ level z} := by ext z; simp
    rw [He]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    have hl : Continuous level := by unfold level; fun_prop
    exact (isClosed_le (forms_continuous g l i j).1 hl).inter
      (isClosed_le (forms_continuous g l i j).2 hl)
  have hEq : programSet g l = baseBox l ∩ {z : Seven | ∀ i j, leftForm g l i j z ≤ level z ∧ rightForm g l i j z ≤ level z} := by
    ext z
    simp only [programSet,mem_setOf_eq,mem_inter_iff,baseBox,mem_prod,mem_Icc,Program,Box,J,CrossEpigraph,leftForm,rightForm,level,and_assoc]
  rw [hEq]
  exact Hb.inter_right Hc

private theorem prob_mix {x y w : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) : (1-w)*x+w*y ∈ Icc (-1:ℝ) 1 :=
  (convex_Icc (-1:ℝ) 1) hx hy (sub_nonneg.mpr hw.2) hw.1 (by ring)

private theorem weight_unit {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (i : Profile) :
    rootWeight a i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := ha
  cases i <;> norm_num [rootWeight] <;> constructor <;> linarith

private theorem response_unit {x y a : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Profile) : response x y a i ∈ Icc (-1:ℝ) 1 := by
  cases i
  · exact hx
  · exact hy
  · convert prob_mix hx hy ha using 1 <;> unfold response <;> ring
  · convert prob_mix hy hx ha using 1 <;> unfold response <;> ring

theorem exact_program_half_witness (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1) :
    Program g l (1/2) (1/2) (1/2) (1/2) (1/2) (1/2) (1/2) := by
  have Hbox : Box l (1/2) := ⟨by linarith,by linarith⟩
  have Hmid : J l (1/2) := ⟨by linarith,by linarith⟩
  have hhalf : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have htable (x : Bool) : midTable l (1/2) x ∈ Icc 0 1 := by
    cases x <;> simp [midTable] <;> constructor <;> linarith
  refine ⟨Hbox,Hbox,Hmid,Hmid,hhalf,hhalf,⟨by norm_num,le_rfl⟩,?_⟩
  intro i j
  have hf := prob_mix (response_unit (hg false false) (hg false true) (htable false) j)
    (response_unit (hg true false) (hg true true) (htable true) j) (weight_unit hhalf i)
  have hr := prob_mix (response_unit (hg false false) (hg true false) (htable false) i)
    (response_unit (hg false true) (hg true true) (htable true) i) (weight_unit hhalf j)
  change forward g (1/2) (midTable l (1/2)) i j ∈ Icc (-1:ℝ) 1 at hf
  change reverse g (1/2) (midTable l (1/2)) i j ∈ Icc (-1:ℝ) 1 at hr
  constructor <;> simp [point,midPair] <;> linarith [hf.1,hf.2,hr.1,hr.2]

theorem exact_program_attains (g : Bool → Bool → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1) :
    ∃ z ∈ programSet g l, ∀ y ∈ programSet g l, level z ≤ level y := by
  have hn : (programSet g l).Nonempty :=
    ⟨(1/2,1/2,1/2,1/2,1/2,1/2,1/2),exact_program_half_witness g hl h3 hg⟩
  have hc : Continuous level := by unfold level; fun_prop
  obtain ⟨z,hz,hmin⟩ := (exact_program_compact g l).exists_isMinOn hn hc.continuousOn
  exact ⟨z,hz,fun y hy => hmin hy⟩

/-- Actual program optimizer realizes the minimum over all feasible
opposite-direction model pairs, under the original hard-anchor condition. -/
theorem exact_program_attained_graph_threshold (g : Bool → Bool → ℝ) {l : ℝ}
    (hl : 0 < l) (h3 : l ≤ 1/3) (hg : ∀ x y, g x y ∈ Icc (-1:ℝ) 1)
    (hplus : ∃ x y, 0 < g x y) (hminus : ∃ x y, g x y < 0) :
    ∃ z ∈ programSet g l, ∃ q, Feasible l q ∧ regretD g q = level z ∧
      ∀ p, Feasible l p → level z ≤ regretD g p := by
  obtain ⟨z,hz,hmin⟩ := exact_program_attains g hl.le h3 hg
  have hzP : Program g l z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 (level z) := hz
  have hδ := hzP.2.2.2.2.2.2.1
  obtain ⟨q,hq,hqD⟩ := (threshold_le_iff_seven_variable g hl hg hplus hminus hδ).2
    ⟨_,_,_,_,_,_,_,hzP,le_rfl⟩
  have hminD (p : PairParams) (hp : Feasible l p) : level z ≤ regretD g p := by
    by_contra! hh
    have ht0 : 0 ≤ regretD g p := by
      let v := point g p .hard0 .hard0
      have hv : v ∈ convexHull ℝ (profilePairs g p) := subset_convexHull ℝ _ ⟨(.hard0,.hard0),rfl⟩
      have hsup := regret_epigraph_iff g p 0 le_rfl hplus hminus
      apply le_of_not_gt
      intro hneg
      obtain ⟨a,_,b,_,H⟩ := hsup.1 hneg.le
      have hbound := regretD_le_of_cross_epigraph g p a b 0 le_rfl H
      -- Bounded nonempty hull: its hard-hard overlap is exactly zero.
      unfold regretD at hneg
      have hh0 : overlap v = 0 := by
        change overlap (point g p .hard0 .hard0) = _
        simp [point,forward,reverse,rootWeight,response,overlap,mul_self_nonneg]
      have hm : 0 ∈ overlap '' convexHull ℝ (profilePairs g p) := ⟨v,hv,hh0⟩
      by_cases hB : BddAbove (overlap '' convexHull ℝ (profilePairs g p))
      · exact (not_lt_of_ge (le_csSup hB hm)) hneg
      · rw [Real.sSup_of_not_bddAbove hB] at hneg
        exact (lt_irrefl 0) hneg
    obtain ⟨a,b,m,n,pPlus,pMinus,t,H,ht⟩ :=
      (threshold_le_iff_seven_variable g hl hg hplus hminus
        ⟨ht0,hh.le.trans hδ.2⟩).1 ⟨p,hp,le_rfl⟩
    exact (not_lt_of_ge ((hmin (a,b,m,n,pPlus,pMinus,t) H).trans ht)) hh
  exact ⟨z,hz,q,hq,le_antisymm hqD (hminD q hq),hminD⟩

#print axioms exact_program_compact
#print axioms exact_program_attains
#print axioms exact_program_attained_graph_threshold
end
end O34
