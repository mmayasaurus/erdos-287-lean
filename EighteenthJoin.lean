module

public import EighteenthCandidate
public import SeventeenthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem eighteenthOverlap : eighteenthCut+1 ≤ seventeenthU+1 := by decide +kernel
theorem eighteenthExtension : seventeenthU < eighteenthU := by decide +kernel
theorem eighteenthJoin (h : intervalExcluded 2 fifteenthInput) : intervalExcluded 2 eighteenthU :=
  intervalExcluded_join _ _ _ _ (seventeenthJoin h) eighteenthWindow eighteenthOverlap
#print axioms eighteenthJoin
end Erdos287
