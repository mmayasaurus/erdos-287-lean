module

public import FiftythirdCandidate
public import FiftysecondJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftythirdOverlap : fiftythirdCut+1 ≤ fiftysecondU+1 := by decide +kernel
theorem fiftythirdExtension : fiftysecondU < fiftythirdU := by decide +kernel
theorem fiftythirdJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftythirdU :=
  intervalExcluded_join _ _ _ _ (fiftysecondJoin h) fiftythirdWindow fiftythirdOverlap
#print axioms fiftythirdJoin
end Erdos287
