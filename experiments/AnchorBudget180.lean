module
public import AnchorBudgetFixture
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem budget_fixture_50_180 (ys : List Nat)
    (hp : ∀ d∈50::ys,0<d) (hg : smallGaps (50::ys))
    (hm : (50::ys).getLast (by simp)=180)
    (hn : ys.length=110) (he : unitSum (50::ys)=1) : False := by
  have hbud := anchor_min_displacement_budget 50 180 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (50::ys).length,(sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat) ≤ 4 := by
    by_contra hh
    have hge : (5:ℚ)≤((∑ i : Fin (50::ys).length,(sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 5≤∑ i : Fin (50::ys).length,(sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 50 180 (50::ys).length=sizeMinMass 50 180 111 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 50 180 111+5/((179:ℚ)*178) := by decide +kernel
    have hge' : (5:ℚ)≤∑ i : Fin (50::ys).length, ((sizeExtreme false 50 180 (50::ys).length i.val-(50::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 50 180 110).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 50 180 110)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (50::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (50::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (50::ys)[ys.length]'(by simp)=180 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=50::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 50 180 110)[i.val]'(by omega)-ys[i.val])≤4 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 50 180 (ys.length+1) i.val-(50::ys)[i.val]'(by have := i.isLt; simp; omega)))≤4 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 50 180 110)[i.val]'(by omega)=sizeExtreme false 50 180 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 50 180 110) ys 50 4 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 50 180 110) 50 4, (50::zs).getLast (by simp)=180 → unitSum (50::zs)≠1 := by decide +kernel
  exact hcheck ys hmem hm he
theorem budget180_count : (budgetWalk (minTail 50 180 110) 50 4).length=12 := by decide +kernel
#print axioms budget180_count
#print axioms budget_fixture_50_180
end Erdos287
