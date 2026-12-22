module

public import FourthJoin
public import FifthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
theorem fifthOverlap : fifthCut+1 ≤ fourthU+1 := by decide +kernel
theorem fifthExtension : fourthU < fifthU := by decide +kernel
theorem fifthJoin (h : intervalExcluded 2 priorU) : intervalExcluded 2 fifthU :=
  intervalExcluded_join _ _ _ _ (fourthJoin h) fifthWindow fifthOverlap
#print axioms fifthJoin
end Erdos287
