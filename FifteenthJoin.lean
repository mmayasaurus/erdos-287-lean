module

public import FifteenthCandidate
public import FourteenthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fifteenthOverlap : fifteenthCut+1 ≤ fourteenthU+1 := by decide +kernel
theorem fifteenthExtension : fourteenthU < fifteenthU := by decide +kernel
theorem fifteenthJoin (h : intervalExcluded 2 thirteenthInput) : intervalExcluded 2 fifteenthU :=
  intervalExcluded_join _ _ _ _ (fourteenthJoin h) fifteenthWindow fifteenthOverlap
#print axioms fifteenthJoin
end Erdos287
