import CompactDenseBitMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def denseShortBits (p:ℕ):ℕ:=Erdos287.bitReach p (((denseList p).take 16).map (fun k:ℕ=>((k:ZMod p)⁻¹).val))

theorem denseShortFull (p:ℕ) (hp:p.Prime) (h:denseShortBits p=2^p-1):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  letI : NeZero p:=⟨hp.ne_zero⟩
  intro r
  let f:ℕ→ℕ:=fun k:ℕ=>((k:ZMod p)⁻¹).val
  change Erdos287.bitReach p (((denseList p).take 16).map f)=2^p-1 at h
  obtain ⟨vs,hvs,he⟩:=Erdos287.saturated_bitReach_all p hp.pos (((denseList p).take 16).map f) h r.val (ZMod.val_lt r)
  change vs.Sublist (((denseList p).take 16).map f) at hvs
  obtain ⟨ks,hks,hmap⟩:=List.sublist_map_iff.mp hvs
  subst vs
  have hnd:ks.Nodup:=((denseList_nodup p).sublist (List.take_sublist 16 (denseList p))).sublist hks
  refine ⟨ks.toFinset,?_,?_⟩
  · rw [←denseList_set]
    intro k hk
    exact List.mem_toFinset.mpr ((List.take_sublist 16 (denseList p)).subset (hks.subset (List.mem_toFinset.mp hk)))
  · apply (ZMod.val_injective p)
    rw [List.sum_toFinset _ hnd]
    have hcast: ((ks.map (fun k:ℕ=>(k:ZMod p)⁻¹)).sum)=((ks.map (fun k:ℕ=>((k:ZMod p)⁻¹).val)).sum:ℕ):=by
      clear hks he hvs hnd
      induction ks with
      | nil => simp
      | cons k ks ih => simp [List.sum_cons,ih,ZMod.natCast_zmod_val]
    rw [hcast,ZMod.val_natCast]
    exact he


#print axioms denseShortFull
end Erdos287.FreeLayerLift
