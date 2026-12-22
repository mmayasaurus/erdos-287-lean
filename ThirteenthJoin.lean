module

public import ThirteenthCandidate
public import TwelfthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirteenthOverlap : thirteenthCut+1 ≤ twelfthU+1 := by decide +kernel
theorem thirteenthExtension : twelfthU < thirteenthU := by decide +kernel
theorem thirteenthJoin (h : intervalExcluded 2 ninthInput) : intervalExcluded 2 thirteenthU :=
  intervalExcluded_join _ _ _ _ (twelfthJoin h) thirteenthWindow thirteenthOverlap
#print axioms thirteenthJoin
end Erdos287
