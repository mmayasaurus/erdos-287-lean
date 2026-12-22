module

public import TwentyfifthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def twentyfourthInput : Nat := 173*((2*(228142690749*2^3494+1)-1)/64)
theorem twentyfifthOverlap : twentyfifthCut+1 ≤ twentyfourthInput+1 := by decide +kernel
theorem twentyfifthExtension : twentyfourthInput < twentyfifthU := by decide +kernel
theorem twentyfifthJoin (h : intervalExcluded 2 twentyfourthInput) : intervalExcluded 2 twentyfifthU :=
  intervalExcluded_join _ _ _ _ h twentyfifthWindow twentyfifthOverlap
#print axioms twentyfifthJoin
end Erdos287
