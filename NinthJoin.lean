module

public import EighthJoin
public import NinthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
theorem ninthOverlap : ninthCut+1 ≤ eighthU+1 := by decide +kernel
theorem ninthExtension : eighthU < ninthU := by decide +kernel
theorem ninthJoin (h : intervalExcluded 2 fifthInput) : intervalExcluded 2 ninthU :=
  intervalExcluded_join _ _ _ _ (eighthJoin h) ninthWindow ninthOverlap
#print axioms ninthJoin
end Erdos287
