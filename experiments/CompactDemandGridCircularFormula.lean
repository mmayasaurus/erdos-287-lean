import CompactDemandGridCircularExact
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The truncated distance to the closest subsequent centre. -/
def circularTruncatedGap (p:ℕ) (A:Finset (ZMod p)) (M:ℕ) (a:ZMod p):ℕ :=
  (insert M ((A.erase a).image (fun b=>(b-a).val))).min' (Finset.insert_nonempty _ _)

theorem circular_gap_formula (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (M:ℕ) (hM:M≤p):
    (A+(Finset.range M).image (fun h:ℕ=>(h:ZMod p))).card=
      ∑ a∈A,circularTruncatedGap p A M a := by
  classical
  apply circular_blocks_exact p A M (circularTruncatedGap p A M) hM
  · intro a ha
    exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · intro a ha b hb hn
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hn.symm,hb⟩,rfl⟩)
  · intro a ha hlt
    have hm:=Finset.min'_mem (insert M ((A.erase a).image (fun b=>(b-a).val))) (Finset.insert_nonempty _ _)
    change circularTruncatedGap p A M a∈_ at hm
    rcases Finset.mem_insert.mp hm with he|he
    · omega
    · obtain ⟨b,hb,heq⟩:=Finset.mem_image.mp he
      exact ⟨b,(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hb).1,heq⟩

#print axioms circular_gap_formula
end Erdos287
