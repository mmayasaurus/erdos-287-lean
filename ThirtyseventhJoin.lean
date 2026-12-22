module

public import ThirtyseventhCandidate
public import ThirtysixthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtyseventhOverlap : thirtyseventhCut+1 ≤ thirtysixthU+1 := by decide +kernel
theorem thirtyseventhExtension : thirtysixthU < thirtyseventhU := by decide +kernel
theorem thirtyseventhJoin (h : intervalExcluded 2 thirtythirdInput) : intervalExcluded 2 thirtyseventhU :=
  intervalExcluded_join _ _ _ _ (thirtysixthJoin h) thirtyseventhWindow thirtyseventhOverlap
#print axioms thirtyseventhJoin
end Erdos287
