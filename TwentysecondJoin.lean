module

public import TwentysecondCandidate
public import TwentyfirstJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentysecondOverlap : twentysecondCut+1 ≤ twentyfirstU+1 := by decide +kernel
theorem twentysecondExtension : twentyfirstU < twentysecondU := by decide +kernel
theorem twentysecondJoin (h : intervalExcluded 2 nineteenthInput) : intervalExcluded 2 twentysecondU :=
  intervalExcluded_join _ _ _ _ (twentyfirstJoin h) twentysecondWindow twentysecondOverlap
#print axioms twentysecondJoin
end Erdos287
