import CompactDenseNativeWeight
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def denseFiniteCheck (lo hi:ℕ):Bool :=
 (List.range' lo (hi-lo)).all (fun p=> if p.Prime then denseQuickBits p==2^p-1 else true)

theorem denseFiniteCheck_sound (lo hi p:ℕ) (h: denseFiniteCheck lo hi=true)
    (hp:p.Prime) (hl:lo≤p) (hh:p<hi): denseQuickBits p=2^p-1:=by
  have hm:p∈List.range' lo (hi-lo):=List.mem_range'.mpr ⟨p-lo,by omega,by omega⟩
  have hc:=List.all_eq_true.mp h p hm
  simpa [hp] using hc

theorem denseCheck0:denseFiniteCheck 13 141=true:=by decide +kernel

#print axioms denseCheck0
end Erdos287.FreeLayerLift
