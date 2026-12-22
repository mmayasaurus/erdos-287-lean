module

public import ThirtiethCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def twentyninthInput : Nat := 173*((2*(8427854107345512*2^3486+1)-1)/64)
theorem thirtiethOverlap : thirtiethCut+1 ≤ twentyninthInput+1 := by decide +kernel
theorem thirtiethExtension : twentyninthInput < thirtiethU := by decide +kernel
theorem thirtiethJoin (h : intervalExcluded 2 twentyninthInput) : intervalExcluded 2 thirtiethU :=
  intervalExcluded_join _ _ _ _ h thirtiethWindow thirtiethOverlap
#print axioms thirtiethJoin
end Erdos287
