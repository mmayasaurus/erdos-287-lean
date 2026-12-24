module
public import AnchorBudgetFixture
public import GapSizeResidue
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem budget_fixture_30_132 (ys : List Nat)
    (hp : ∀ d∈30::ys,0<d) (hg : smallGaps (30::ys))
    (hm : (30::ys).getLast (by simp)=132)
    (hn : ys.length=76) (he : unitSum (30::ys)=1)
    (hmod : ((30::ys).map (fun d=>1749342047920660916901891145781670987072592322134428432000/d)).sum%13=0) : False := by
  have hbud := anchor_min_displacement_budget 30 132 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (30::ys).length,(sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat) ≤ 9 := by
    by_contra hh
    have hge : (10:ℚ)≤((∑ i : Fin (30::ys).length,(sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 10≤∑ i : Fin (30::ys).length,(sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 30 132 (30::ys).length=sizeMinMass 30 132 77 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 30 132 77+10/((131:ℚ)*130) := by decide +kernel
    have hge' : (10:ℚ)≤∑ i : Fin (30::ys).length, ((sizeExtreme false 30 132 (30::ys).length i.val-(30::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 30 132 76).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 30 132 76)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (30::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (30::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (30::ys)[ys.length]'(by simp)=132 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=30::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 30 132 76)[i.val]'(by omega)-ys[i.val])≤9 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 30 132 (ys.length+1) i.val-(30::ys)[i.val]'(by have := i.isLt; simp; omega)))≤9 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 30 132 76)[i.val]'(by omega)=sizeExtreme false 30 132 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 30 132 76) ys 30 9 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 30 132 76) 30 9, (30::zs).getLast (by simp)=132 → ((30::zs).map (fun d=>1749342047920660916901891145781670987072592322134428432000/d)).sum%13≠0 := by decide +kernel
  exact hcheck ys hmem hm hmod
theorem budget132_count : (budgetWalk (minTail 30 132 76) 30 9).length=97 := by decide +kernel

theorem budget_combined_30_132 (ys : List Nat) (h : Counterexample (30::ys))
    (hm : (30::ys).getLast (by simp)=132) (hn : ys.length=76) : False := by
  have hp : ∀ d∈30::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hdiv : ∀ d∈30::ys,d∣1749342047920660916901891145781670987072592322134428432000 := by
    intro d hd
    have h1 : 30≤d := by
      rcases List.mem_cons.mp hd with rfl|hd
      · rfl
      · exact ((List.pairwise_cons.mp (smallGaps_ordered _ h.2.2.1)).1 d hd).le
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hd
    have h2 := gap_index_distance (30::ys) h.2.2.1 i ys.length (by simpa using hi) (by simp)
    have hl : (30::ys)[ys.length]'(by simp)=132 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=30::ys) (by simp)
      simpa using hh.trans hm
    rw [hl,hi'] at h2
    have h3 : d≤132 := by omega
    exact (show ∀ x∈List.range' 30 103,x∣1749342047920660916901891145781670987072592322134428432000 by decide +kernel) d (List.mem_range'_1.mpr (by omega))
  have hs := sum_div_eq_of_cleared 1749342047920660916901891145781670987072592322134428432000 (30::ys) hp hdiv h.2.2.2
  exact budget_fixture_30_132 ys hp h.2.2.1 hm hn he (by rw [hs])
theorem budget132_witness :
    let xs : List Nat := [30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 65, 67, 69, 71, 73, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132]
    xs.length=77 ∧ smallGaps xs ∧ ((xs.map (fun d=>1749342047920660916901891145781670987072592322134428432000/d)).sum%13=0) := by simp [smallGaps]
#print axioms budget132_witness
#print axioms budget_fixture_30_132
#print axioms budget_combined_30_132
#print axioms budget132_count
end Erdos287
