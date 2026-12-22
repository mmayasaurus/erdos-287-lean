module

public import TwentyninthCandidate
public import TwentyeighthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentyninthOverlap : twentyninthCut+1 ≤ twentyeighthU+1 := by decide +kernel
theorem twentyninthExtension : twentyeighthU < twentyninthU := by decide +kernel
theorem twentyninthJoin (h : intervalExcluded 2 twentysixthInput) : intervalExcluded 2 twentyninthU :=
  intervalExcluded_join _ _ _ _ (twentyeighthJoin h) twentyninthWindow twentyninthOverlap
#print axioms twentyninthJoin
end Erdos287
