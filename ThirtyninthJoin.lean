module

public import ThirtyninthCandidate
public import ThirtyeighthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtyninthOverlap : thirtyninthCut+1 ≤ thirtyeighthU+1 := by decide +kernel
theorem thirtyninthExtension : thirtyeighthU < thirtyninthU := by decide +kernel
theorem thirtyninthJoin (h : intervalExcluded 2 thirtyseventhInput) : intervalExcluded 2 thirtyninthU :=
  intervalExcluded_join _ _ _ _ (thirtyeighthJoin h) thirtyninthWindow thirtyninthOverlap
#print axioms thirtyninthJoin
end Erdos287
