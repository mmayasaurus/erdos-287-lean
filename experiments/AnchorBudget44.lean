module
public import AnchorBudgetFixture
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem budget_fixture_10_44 (ys : List Nat)
    (hp : ∀ d∈10::ys,0<d) (hg : smallGaps (10::ys))
    (hm : (10::ys).getLast (by simp)=44)
    (hn : ys.length=24) (he : unitSum (10::ys)=1) : False := by
  have hbud := anchor_min_displacement_budget 10 44 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (10::ys).length,(sizeExtreme false 10 44 (10::ys).length i.val-(10::ys)[i.val]:Nat) ≤ 8 := by
    by_contra hh
    have hge : (9:ℚ)≤((∑ i : Fin (10::ys).length,(sizeExtreme false 10 44 (10::ys).length i.val-(10::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 9≤∑ i : Fin (10::ys).length,(sizeExtreme false 10 44 (10::ys).length i.val-(10::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 10 44 (10::ys).length=sizeMinMass 10 44 25 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 10 44 25+9/((43:ℚ)*42) := by decide +kernel
    have hge' : (9:ℚ)≤∑ i : Fin (10::ys).length, ((sizeExtreme false 10 44 (10::ys).length i.val-(10::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 10 44 24).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 10 44 24)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (10::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (10::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (10::ys)[ys.length]'(by simp)=44 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=10::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 10 44 24)[i.val]'(by omega)-ys[i.val])≤8 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 10 44 (ys.length+1) i.val-(10::ys)[i.val]'(by have := i.isLt; simp; omega)))≤8 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 10 44 24)[i.val]'(by omega)=sizeExtreme false 10 44 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 10 44 24) ys 10 8 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 10 44 24) 10 8, (10::zs).getLast (by simp)=44 → unitSum (10::zs)≠1 := by decide +kernel
  exact hcheck ys hmem hm he
#print axioms budget_fixture_10_44
end Erdos287
