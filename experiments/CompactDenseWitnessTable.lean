import CompactDenseWitness
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def denseTableCheck (lo:ℕ) (rows:List (List ℕ)):Bool :=
 (rows.zipIdx lo).all (fun x=>if x.2.Prime then denseWitnessCheck x.2 x.1 else true)

theorem denseTableCheck_sound (lo:ℕ) (rows:List (List ℕ)) (p:ℕ)
    (h:denseTableCheck lo rows=true) (hp:p.Prime) (hl:lo≤p) (hh:p<lo+rows.length):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  have hi:p-lo<rows.length:=by omega
  let w:=rows[p-lo]
  have hm:(w,p)∈rows.zipIdx lo:=by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    exact ⟨hl,by simp [List.getElem?_eq_getElem hi,w]⟩
  have hc:=List.all_eq_true.mp h (w,p) hm
  exact denseWitnessFull p hp w (by simpa [hp] using hc)

#print axioms denseTableCheck_sound
end Erdos287.FreeLayerLift
