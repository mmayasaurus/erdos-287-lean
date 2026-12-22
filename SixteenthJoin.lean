module

public import SixteenthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def fifteenthInput : Nat := 173*((2*(30653571750*2^3484+1)-1)/64)
theorem sixteenthOverlap : sixteenthCut+1 ≤ fifteenthInput+1 := by decide +kernel
theorem sixteenthExtension : fifteenthInput < sixteenthU := by decide +kernel
theorem sixteenthJoin (h : intervalExcluded 2 fifteenthInput) : intervalExcluded 2 sixteenthU :=
  intervalExcluded_join _ _ _ _ h sixteenthWindow sixteenthOverlap
#print axioms sixteenthJoin
end Erdos287
