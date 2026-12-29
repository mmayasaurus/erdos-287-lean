import CompactDenseExplicit
import SaturationCertificate
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def denseList (p:ℕ):List ℕ :=
  (List.range' ((49*p+399)/400) (45*p/100+1-(49*p+399)/400)).map (fun j=>2*j)

theorem denseList_set (p:ℕ):(denseList p).toFinset=denseTopMenu p:=by
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hk)
    have hj' := List.mem_range'.mp hj
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr (by omega),rfl⟩
  · intro hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    have hj':=Finset.mem_Icc.mp hj
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨j,?_,rfl⟩
    apply List.mem_range'.mpr
    refine ⟨j-(49*p+399)/400,?_,?_⟩
    · omega
    · omega

theorem denseList_nodup (p:ℕ):(denseList p).Nodup:=by
  unfold denseList
  exact (List.nodup_range').map (fun a b h=>by omega)

def denseBits (p:ℕ):ℕ:=Erdos287.bitReach p ((denseList p).map (fun k:ℕ=>((k:ZMod p)⁻¹).val))

theorem denseBits_full (p:ℕ) (hp:p.Prime) (h:denseBits p=2^p-1):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  letI : NeZero p:=⟨hp.ne_zero⟩
  intro r
  let f:ℕ→ℕ:=fun k:ℕ=>((k:ZMod p)⁻¹).val
  change Erdos287.bitReach p ((denseList p).map f)=2^p-1 at h
  obtain ⟨vs,hvs,he⟩:=Erdos287.saturated_bitReach_all p hp.pos ((denseList p).map f) h r.val (ZMod.val_lt r)
  change vs.Sublist ((denseList p).map f) at hvs
  obtain ⟨ks,hks,hmap⟩:=List.sublist_map_iff.mp hvs
  subst vs
  have hnd:ks.Nodup:=(denseList_nodup p).sublist hks
  refine ⟨ks.toFinset,?_,?_⟩
  · rw [←denseList_set]
    intro k hk
    exact List.mem_toFinset.mpr (hks.subset (List.mem_toFinset.mp hk))
  · apply (ZMod.val_injective p)
    rw [List.sum_toFinset _ hnd]
    have hcast: ((ks.map (fun k:ℕ=>(k:ZMod p)⁻¹)).sum)=((ks.map (fun k:ℕ=>((k:ZMod p)⁻¹).val)).sum:ℕ):=by
      clear hks he hvs hnd
      induction ks with
      | nil => simp
      | cons k ks ih => simp [List.sum_cons,ih,ZMod.natCast_zmod_val]
    rw [hcast,ZMod.val_natCast]
    exact he

#print axioms denseBits_full
end Erdos287.FreeLayerLift
