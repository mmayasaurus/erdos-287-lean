module

public import FourteenthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def thirteenthInput : Nat := 173*((2*(1084715760*2^3486+1)-1)/64)
theorem fourteenthOverlap : fourteenthCut+1 ≤ thirteenthInput+1 := by decide +kernel
theorem fourteenthExtension : thirteenthInput < fourteenthU := by decide +kernel
theorem fourteenthJoin (h : intervalExcluded 2 thirteenthInput) : intervalExcluded 2 fourteenthU :=
  intervalExcluded_join _ _ _ _ h fourteenthWindow fourteenthOverlap
#print axioms fourteenthJoin
end Erdos287
