module

public import TwentyeighthCandidate
public import TwentyseventhJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twentyeighthOverlap : twentyeighthCut+1 ≤ twentyseventhU+1 := by decide +kernel
theorem twentyeighthExtension : twentyseventhU < twentyeighthU := by decide +kernel
theorem twentyeighthJoin (h : intervalExcluded 2 twentysixthInput) : intervalExcluded 2 twentyeighthU :=
  intervalExcluded_join _ _ _ _ (twentyseventhJoin h) twentyeighthWindow twentyeighthOverlap
#print axioms twentyeighthJoin
end Erdos287
