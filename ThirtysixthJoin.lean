module

public import ThirtysixthCandidate
public import ThirtyfifthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtysixthOverlap : thirtysixthCut+1 ≤ thirtyfifthU+1 := by decide +kernel
theorem thirtysixthExtension : thirtyfifthU < thirtysixthU := by decide +kernel
theorem thirtysixthJoin (h : intervalExcluded 2 thirtythirdInput) : intervalExcluded 2 thirtysixthU :=
  intervalExcluded_join _ _ _ _ (thirtyfifthJoin h) thirtysixthWindow thirtysixthOverlap
#print axioms thirtysixthJoin
end Erdos287
