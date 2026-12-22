module

public import TwentysixthCandidate
public import TwentyfifthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentysixthOverlap : twentysixthCut+1 ≤ twentyfifthU+1 := by decide +kernel
theorem twentysixthExtension : twentyfifthU < twentysixthU := by decide +kernel
theorem twentysixthJoin (h : intervalExcluded 2 twentyfourthInput) : intervalExcluded 2 twentysixthU :=
  intervalExcluded_join _ _ _ _ (twentyfifthJoin h) twentysixthWindow twentysixthOverlap
#print axioms twentysixthJoin
end Erdos287
