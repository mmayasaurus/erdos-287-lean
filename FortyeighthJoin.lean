module

public import FortyeighthCandidate
public import FortyseventhJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortyeighthOverlap : fortyeighthCut+1 ≤ fortyseventhU+1 := by decide +kernel
theorem fortyeighthExtension : fortyseventhU < fortyeighthU := by decide +kernel
theorem fortyeighthJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fortyeighthU :=
  intervalExcluded_join _ _ _ _ (fortyseventhJoin h) fortyeighthWindow fortyeighthOverlap
#print axioms fortyeighthJoin
end Erdos287
