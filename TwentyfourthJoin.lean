module

public import TwentyfourthCandidate
public import TwentythirdJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentyfourthOverlap : twentyfourthCut+1 ≤ twentythirdU+1 := by decide +kernel
theorem twentyfourthExtension : twentythirdU < twentyfourthU := by decide +kernel
theorem twentyfourthJoin (h : intervalExcluded 2 nineteenthInput) : intervalExcluded 2 twentyfourthU :=
  intervalExcluded_join _ _ _ _ (twentythirdJoin h) twentyfourthWindow twentyfourthOverlap
#print axioms twentyfourthJoin
end Erdos287
