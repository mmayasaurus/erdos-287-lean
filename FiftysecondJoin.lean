module

public import FiftysecondCandidate
public import FiftyfirstJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftysecondOverlap : fiftysecondCut+1 ≤ fiftyfirstU+1 := by decide +kernel
theorem fiftysecondExtension : fiftyfirstU < fiftysecondU := by decide +kernel
theorem fiftysecondJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftysecondU :=
  intervalExcluded_join _ _ _ _ (fiftyfirstJoin h) fiftysecondWindow fiftysecondOverlap
#print axioms fiftysecondJoin
end Erdos287
