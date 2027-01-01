import XingPinnedPropagation
import XingLCMTopRowNumerator
open scoped BigOperators
namespace Erdos287

/-- Reachable exact cleared numerators using an optional cofactor
menu. All computations are on the small cofactor grid. -/
def xingTopSumDP (w:ℕ→ℕ):List ℕ→Finset ℕ
  | []=>{0}
  | j::js=>xingTopSumDP w js ∪ (xingTopSumDP w js).image (fun x=>w j+x)

theorem xing_top_sum_dp_sound (w:ℕ→ℕ) (L:List ℕ) (T:Finset ℕ)
    (hL:L.Nodup) (hT:T⊆L.toFinset):
    (∑ j∈T,w j)∈xingTopSumDP w L := by
  classical
  induction L generalizing T with
  | nil=>
    have he:T=∅:=Finset.subset_empty.mp (by simpa using hT)
    simp [he,xingTopSumDP]
  | cons j L ih=>
    have hN: j∉L:=(List.nodup_cons.mp hL).1
    have htail: L.Nodup:=(List.nodup_cons.mp hL).2
    by_cases hj:j∈T
    · have hsub:T.erase j⊆L.toFinset:=by
        intro x hx
        have h: x∈j::L:=List.mem_toFinset.mp (hT (Finset.mem_of_mem_erase hx))
        exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left (Finset.ne_of_mem_erase hx))
      have ht:=ih (T.erase j) htail hsub
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨_,ht,?_⟩
      rw [Nat.add_comm,Finset.sum_erase_add _ _ hj]
    · have hsub:T⊆L.toFinset:=by
        intro x hx
        have h: x∈j::L:=List.mem_toFinset.mp (hT hx)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left (fun h=>hj (h ▸ hx)))
      exact Finset.mem_union_left _ (ih T htail hsub)

#print axioms xing_top_sum_dp_sound
end Erdos287
