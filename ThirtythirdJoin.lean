module

public import ThirtythirdCandidate
public import ThirtysecondJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtythirdOverlap : thirtythirdCut+1 ≤ thirtysecondU+1 := by decide +kernel
theorem thirtythirdExtension : thirtysecondU < thirtythirdU := by decide +kernel
theorem thirtythirdJoin (h : intervalExcluded 2 twentyninthInput) : intervalExcluded 2 thirtythirdU :=
  intervalExcluded_join _ _ _ _ (thirtysecondJoin h) thirtythirdWindow thirtythirdOverlap
#print axioms thirtythirdJoin
end Erdos287
