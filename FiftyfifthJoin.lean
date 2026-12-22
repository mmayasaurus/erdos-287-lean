module

public import FiftyfifthCandidate
public import FiftyfourthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftyfifthOverlap : fiftyfifthCut+1 ≤ fiftyfourthU+1 := by decide +kernel
theorem fiftyfifthExtension : fiftyfourthU < fiftyfifthU := by decide +kernel
theorem fiftyfifthJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftyfifthU :=
  intervalExcluded_join _ _ _ _ (fiftyfourthJoin h) fiftyfifthWindow fiftyfifthOverlap
#print axioms fiftyfifthJoin
end Erdos287
