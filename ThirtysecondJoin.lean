module

public import ThirtysecondCandidate
public import ThirtyfirstJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtysecondOverlap : thirtysecondCut+1 ≤ thirtyfirstU+1 := by decide +kernel
theorem thirtysecondExtension : thirtyfirstU < thirtysecondU := by decide +kernel
theorem thirtysecondJoin (h : intervalExcluded 2 twentyninthInput) : intervalExcluded 2 thirtysecondU :=
  intervalExcluded_join _ _ _ _ (thirtyfirstJoin h) thirtysecondWindow thirtysecondOverlap
#print axioms thirtysecondJoin
end Erdos287
