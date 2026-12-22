module

public import TwentyfirstCandidate
public import TwentiethJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentyfirstOverlap : twentyfirstCut+1 ≤ twentiethU+1 := by decide +kernel
theorem twentyfirstExtension : twentiethU < twentyfirstU := by decide +kernel
theorem twentyfirstJoin (h : intervalExcluded 2 nineteenthInput) : intervalExcluded 2 twentyfirstU :=
  intervalExcluded_join _ _ _ _ (twentiethJoin h) twentyfirstWindow twentyfirstOverlap
#print axioms twentyfirstJoin
end Erdos287
