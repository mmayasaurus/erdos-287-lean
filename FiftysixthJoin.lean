module

public import FiftysixthCandidate
public import FiftyfifthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftysixthOverlap : fiftysixthCut+1 ≤ fiftyfifthU+1 := by decide +kernel
theorem fiftysixthExtension : fiftyfifthU < fiftysixthU := by decide +kernel
theorem fiftysixthJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftysixthU :=
  intervalExcluded_join _ _ _ _ (fiftyfifthJoin h) fiftysixthWindow fiftysixthOverlap
#print axioms fiftysixthJoin
end Erdos287
