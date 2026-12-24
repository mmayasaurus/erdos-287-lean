module
public import AnchorBudgetFixture
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem budget_fixture_15_63 (ys : List Nat)
    (hp : ∀ d∈15::ys,0<d) (hg : smallGaps (15::ys))
    (hm : (15::ys).getLast (by simp)=63)
    (hn : ys.length=36) (he : unitSum (15::ys)=1) : False := by
  have hbud := anchor_min_displacement_budget 15 63 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (15::ys).length,(sizeExtreme false 15 63 (15::ys).length i.val-(15::ys)[i.val]:Nat) ≤ 2 := by
    by_contra hh
    have hge : (3:ℚ)≤((∑ i : Fin (15::ys).length,(sizeExtreme false 15 63 (15::ys).length i.val-(15::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 3≤∑ i : Fin (15::ys).length,(sizeExtreme false 15 63 (15::ys).length i.val-(15::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 15 63 (15::ys).length=sizeMinMass 15 63 37 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 15 63 37+3/((62:ℚ)*61) := by decide +kernel
    have hge' : (3:ℚ)≤∑ i : Fin (15::ys).length, ((sizeExtreme false 15 63 (15::ys).length i.val-(15::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 15 63 36).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 15 63 36)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (15::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (15::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (15::ys)[ys.length]'(by simp)=63 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=15::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 15 63 36)[i.val]'(by omega)-ys[i.val])≤2 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 15 63 (ys.length+1) i.val-(15::ys)[i.val]'(by have := i.isLt; simp; omega)))≤2 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 15 63 36)[i.val]'(by omega)=sizeExtreme false 15 63 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 15 63 36) ys 15 2 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 15 63 36) 15 2, (15::zs).getLast (by simp)=63 → unitSum (15::zs)≠1 := by decide +kernel
  exact hcheck ys hmem hm he
#print axioms budget_fixture_15_63
end Erdos287
