module

public import TwentiethCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def nineteenthInput : Nat := 173*((2*(6323283393*2^3492+1)-1)/64)
theorem twentiethOverlap : twentiethCut+1 ≤ nineteenthInput+1 := by decide +kernel
theorem twentiethExtension : nineteenthInput < twentiethU := by decide +kernel
theorem twentiethJoin (h : intervalExcluded 2 nineteenthInput) : intervalExcluded 2 twentiethU :=
  intervalExcluded_join _ _ _ _ h twentiethWindow twentiethOverlap
#print axioms twentiethJoin
end Erdos287
