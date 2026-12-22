module

public import SeventhJoin
public import EighthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
theorem eighthOverlap : eighthCut+1 ≤ seventhU+1 := by decide +kernel
theorem eighthExtension : seventhU < eighthU := by decide +kernel
theorem eighthJoin (h : intervalExcluded 2 fifthInput) : intervalExcluded 2 eighthU :=
  intervalExcluded_join _ _ _ _ (seventhJoin h) eighthWindow eighthOverlap
#print axioms eighthJoin
end Erdos287
