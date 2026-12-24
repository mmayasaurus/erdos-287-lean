module
public import BudgetResidueDP
public import GapSizeResidue
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dp_budget_fixture_15_72 (ys : List Nat)
    (hp : ∀ d∈15::ys,0<d) (hg : smallGaps (15::ys))
    (hm : (15::ys).getLast (by simp)=72)
    (hn : ys.length=39) (he : unitSum (15::ys)=1)
    (hmod : ((15::ys).map (fun d=>5624043567677125526551547131200/d)).sum%11=0) : False := by
  have hbud := anchor_min_displacement_budget 15 72 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (15::ys).length,(sizeExtreme false 15 72 (15::ys).length i.val-(15::ys)[i.val]:Nat) ≤ 11 := by
    by_contra hh
    have hge : (12:ℚ)≤((∑ i : Fin (15::ys).length,(sizeExtreme false 15 72 (15::ys).length i.val-(15::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 12≤∑ i : Fin (15::ys).length,(sizeExtreme false 15 72 (15::ys).length i.val-(15::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 15 72 (15::ys).length=sizeMinMass 15 72 40 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 15 72 40+12/((71:ℚ)*70) := by decide +kernel
    have hge' : (12:ℚ)≤∑ i : Fin (15::ys).length, ((sizeExtreme false 15 72 (15::ys).length i.val-(15::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 15 72 39).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 15 72 39)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (15::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (15::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (15::ys)[ys.length]'(by simp)=72 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=15::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 15 72 39)[i.val]'(by omega)-ys[i.val])≤11 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 15 72 (ys.length+1) i.val-(15::ys)[i.val]'(by have := i.isLt; simp; omega)))≤11 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 15 72 39)[i.val]'(by omega)=sizeExtreme false 15 72 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 15 72 39) ys 15 11 hg hl hdom htail
  have hbits := budgetResidueBits_complete 11 5624043567677125526551547131200 72 (by decide) (minTail 15 72 39) ys 15 11 hmem hm
  have htailmod : ((ys.map (fun d=>5624043567677125526551547131200/d)).sum)%11=0 := by
    simp only [List.map_cons,List.sum_cons] at hmod
    rw [Nat.add_mod] at hmod
    norm_num at hmod
    exact hmod
  rw [htailmod] at hbits
  have htable := budgetTable_correct 11 5624043567677125526551547131200 72 72 11 (minTail 15 72 39)
    (by decide +kernel) 15 11 (by decide) (by decide)
  have hcheck : (((budgetTable 11 5624043567677125526551547131200 72 72 11 (minTail 15 72 39))[15]!).getD 11 0).testBit 0=false := by decide +kernel
  rw [←htable,hcheck] at hbits
  contradiction
theorem dp_budget72_count : (budgetWalk (minTail 15 72 39) 15 11).length=195 := by decide +kernel

theorem dp_budget72_witness :
    let xs : List Nat := [15,17,19,21,22,24,26,28,30,32,33,35,37,39,41,43,44,46,48,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,67,68,69,70,71,72]
    xs.length=40 ∧ smallGaps xs ∧ ((xs.map (fun d=>5624043567677125526551547131200/d)).sum%11=0) := by simp [smallGaps]

theorem dp_budget72_mod_alone_feasible :
    (weightedBoundaryBits (11*59)
      (fun d=>let r:=(5624043567677125526551547131200/d)%11; r+11*((60-r)*43%59))
      false true (List.range' 15 58)).testBit 99 = true := by decide +kernel

theorem dp_budget_combined_15_72 (ys : List Nat) (h : Counterexample (15::ys))
    (hm : (15::ys).getLast (by simp)=72) (hn : ys.length=39) : False := by
  have hp : ∀ d∈15::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hdiv : ∀ d∈15::ys,d∣5624043567677125526551547131200 := by
    intro d hd
    have h1 : 15≤d := by
      rcases List.mem_cons.mp hd with rfl|hd
      · rfl
      · exact ((List.pairwise_cons.mp (smallGaps_ordered _ h.2.2.1)).1 d hd).le
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hd
    have h2 := gap_index_distance (15::ys) h.2.2.1 i ys.length (by simpa using hi) (by simp)
    have hl : (15::ys)[ys.length]'(by simp)=72 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=15::ys) (by simp)
      simpa using hh.trans hm
    rw [hl,hi'] at h2
    have h3 : d≤72 := by omega
    exact (show ∀ x∈List.range' 15 58,x∣5624043567677125526551547131200 by decide +kernel) d (List.mem_range'_1.mpr (by omega))
  have hs := sum_div_eq_of_cleared 5624043567677125526551547131200 (15::ys) hp hdiv h.2.2.2
  exact dp_budget_fixture_15_72 ys hp h.2.2.1 hm hn he (by rw [hs])
#print axioms dp_budget_fixture_15_72
#print axioms dp_budget_combined_15_72
#print axioms dp_budget72_count
#print axioms dp_budget72_mod_alone_feasible
#print axioms dp_budget72_witness
end Erdos287
