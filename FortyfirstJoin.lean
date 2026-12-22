module

public import FortyfirstCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def fortiethInput : Nat := 173*((2*(115846917291202944*2^3498+1)-1)/64)
theorem fortyfirstOverlap : fortyfirstCut+1 ≤ fortiethInput+1 := by decide +kernel
theorem fortyfirstExtension : fortiethInput < fortyfirstU := by decide +kernel
theorem fortyfirstJoin (h : intervalExcluded 2 fortiethInput) : intervalExcluded 2 fortyfirstU :=
  intervalExcluded_join _ _ _ _ h fortyfirstWindow fortyfirstOverlap
#print axioms fortyfirstJoin
end Erdos287
