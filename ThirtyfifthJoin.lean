module

public import ThirtyfifthCandidate
public import ThirtyfourthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtyfifthOverlap : thirtyfifthCut+1 ≤ thirtyfourthU+1 := by decide +kernel
theorem thirtyfifthExtension : thirtyfourthU < thirtyfifthU := by decide +kernel
theorem thirtyfifthJoin (h : intervalExcluded 2 thirtythirdInput) : intervalExcluded 2 thirtyfifthU :=
  intervalExcluded_join _ _ _ _ (thirtyfourthJoin h) thirtyfifthWindow thirtyfifthOverlap
#print axioms thirtyfifthJoin
end Erdos287
