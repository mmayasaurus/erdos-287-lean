module
public import AnchorBudgetFixture
public import GapSizeResidue
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem budget_fixture_50_199 (ys : List Nat)
    (hp : ∀ d∈50::ys,0<d) (hg : smallGaps (50::ys))
    (hm : (50::ys).getLast (by simp)=199)
    (hn : ys.length=119) (he : unitSum (50::ys)=1)
    (hmod : ((50::ys).map (fun d=>337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000/d)).sum%19=0) : False := by
  have hbud := anchor_min_displacement_budget 50 199 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (50::ys).length,(sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat) ≤ 14 := by
    by_contra hh
    have hge : (15:ℚ)≤((∑ i : Fin (50::ys).length,(sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 15≤∑ i : Fin (50::ys).length,(sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 50 199 (50::ys).length=sizeMinMass 50 199 120 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 50 199 120+15/((198:ℚ)*197) := by decide +kernel
    have hge' : (15:ℚ)≤∑ i : Fin (50::ys).length, ((sizeExtreme false 50 199 (50::ys).length i.val-(50::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 50 199 119).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 50 199 119)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (50::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (50::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (50::ys)[ys.length]'(by simp)=199 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=50::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 50 199 119)[i.val]'(by omega)-ys[i.val])≤14 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 50 199 (ys.length+1) i.val-(50::ys)[i.val]'(by have := i.isLt; simp; omega)))≤14 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 50 199 119)[i.val]'(by omega)=sizeExtreme false 50 199 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 50 199 119) ys 50 14 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 50 199 119) 50 14, (50::zs).getLast (by simp)=199 → ((50::zs).map (fun d=>337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000/d)).sum%19≠0 := by decide +kernel
  exact hcheck ys hmem hm hmod
theorem budget199_count : (budgetWalk (minTail 50 199 119) 50 14).length=508 := by decide +kernel

theorem budget_combined_50_199 (ys : List Nat) (h : Counterexample (50::ys))
    (hm : (50::ys).getLast (by simp)=199) (hn : ys.length=119) : False := by
  have hp : ∀ d∈50::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hdiv : ∀ d∈50::ys,d∣337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 := by
    intro d hd
    have h1 : 50≤d := by
      rcases List.mem_cons.mp hd with rfl|hd
      · rfl
      · exact ((List.pairwise_cons.mp (smallGaps_ordered _ h.2.2.1)).1 d hd).le
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hd
    have h2 := gap_index_distance (50::ys) h.2.2.1 i ys.length (by simpa using hi) (by simp)
    have hl : (50::ys)[ys.length]'(by simp)=199 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=50::ys) (by simp)
      simpa using hh.trans hm
    rw [hl,hi'] at h2
    have h3 : d≤199 := by omega
    exact (show ∀ x∈List.range' 50 150,x∣337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 by decide +kernel) d (List.mem_range'_1.mpr (by omega))
  have hs := sum_div_eq_of_cleared 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 (50::ys) hp hdiv h.2.2.2
  exact budget_fixture_50_199 ys hp h.2.2.1 hm hn he (by rw [hs])
theorem budget199_witness :
    let xs : List Nat := [50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199]
    xs.length=120 ∧ smallGaps xs ∧ ((xs.map (fun d=>337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000/d)).sum%19=0) := by simp [smallGaps]
#print axioms budget199_witness
#print axioms budget_fixture_50_199
#print axioms budget_combined_50_199
#print axioms budget199_count
end Erdos287
