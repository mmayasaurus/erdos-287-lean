module

public import FiftyfirstCandidate
public import FiftiethJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftyfirstOverlap : fiftyfirstCut+1 ≤ fiftiethU+1 := by decide +kernel
theorem fiftyfirstExtension : fiftiethU < fiftyfirstU := by decide +kernel
theorem fiftyfirstJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftyfirstU :=
  intervalExcluded_join _ _ _ _ (fiftiethJoin h) fiftyfirstWindow fiftyfirstOverlap
#print axioms fiftyfirstJoin
end Erdos287
