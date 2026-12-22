module

public import FortyfifthCandidate
public import FortyfourthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortyfifthOverlap : fortyfifthCut+1 ≤ fortyfourthU+1 := by decide +kernel
theorem fortyfifthExtension : fortyfourthU < fortyfifthU := by decide +kernel
theorem fortyfifthJoin (h : intervalExcluded 2 fortysecondInput) : intervalExcluded 2 fortyfifthU :=
  intervalExcluded_join _ _ _ _ (fortyfourthJoin h) fortyfifthWindow fortyfifthOverlap
#print axioms fortyfifthJoin
end Erdos287
