module

public import ThirdCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def priorU : Nat := 173*((2*(20251094949*2^3466+1)-1)/64)
theorem thirdOverlap : thirdCut+1 ≤ priorU+1 := by decide +kernel
theorem thirdExtension : priorU < thirdU := by decide +kernel
theorem thirdJoin (h : intervalExcluded 2 priorU) : intervalExcluded 2 thirdU :=
  intervalExcluded_join _ _ _ _ h thirdWindow thirdOverlap
#print axioms thirdJoin
end Erdos287
