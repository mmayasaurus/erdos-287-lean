module

public import FiftyfourthCandidate
public import FiftythirdJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftyfourthOverlap : fiftyfourthCut+1 ≤ fiftythirdU+1 := by decide +kernel
theorem fiftyfourthExtension : fiftythirdU < fiftyfourthU := by decide +kernel
theorem fiftyfourthJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftyfourthU :=
  intervalExcluded_join _ _ _ _ (fiftythirdJoin h) fiftyfourthWindow fiftyfourthOverlap
#print axioms fiftyfourthJoin
end Erdos287
