module

public import TwentythirdCandidate
public import TwentysecondJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentythirdOverlap : twentythirdCut+1 ≤ twentysecondU+1 := by decide +kernel
theorem twentythirdExtension : twentysecondU < twentythirdU := by decide +kernel
theorem twentythirdJoin (h : intervalExcluded 2 nineteenthInput) : intervalExcluded 2 twentythirdU :=
  intervalExcluded_join _ _ _ _ (twentysecondJoin h) twentythirdWindow twentythirdOverlap
#print axioms twentythirdJoin
end Erdos287
