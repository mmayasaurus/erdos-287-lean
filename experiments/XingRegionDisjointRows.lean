import XingRestoreRegionMinimal
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Disjoint equal-mass rows combine into an equal-mass region,
even when the sites are scattered throughout the interval. -/
theorem xing_region_disjoint_rows (A B:Finset ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n):
    (∑ n∈A∩I.biUnion R,(1:ℚ)/n)=∑ n∈B∩I.biUnion R,(1:ℚ)/n := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hd' : Disjoint (R i) (I.biUnion R) := by
      apply Finset.disjoint_left.mpr
      intro n hn h
      obtain ⟨j,hj,hnj⟩:=Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h=>hi (h.symm ▸ hj))) hn hnj
    have ha:Disjoint (A∩R i) (A∩I.biUnion R):=hd'.mono Finset.inter_subset_right Finset.inter_subset_right
    have hb:Disjoint (B∩R i) (B∩I.biUnion R):=hd'.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.biUnion_insert,Finset.inter_union_distrib_left,Finset.inter_union_distrib_left,Finset.sum_union ha,Finset.sum_union hb]
    rw [hm i (Finset.mem_insert_self _ _),ih (fun a ha b hb hab=>hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab) (fun a ha=>hm a (Finset.mem_insert_of_mem ha))]
#print axioms xing_region_disjoint_rows
end
end Erdos287
