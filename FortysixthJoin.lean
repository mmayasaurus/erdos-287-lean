module

public import FortysixthCandidate
public import FortyfifthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortysixthOverlap : fortysixthCut+1 ≤ fortyfifthU+1 := by decide +kernel
theorem fortysixthExtension : fortyfifthU < fortysixthU := by decide +kernel
theorem fortysixthJoin (h : intervalExcluded 2 fortysecondInput) : intervalExcluded 2 fortysixthU :=
  intervalExcluded_join _ _ _ _ (fortyfifthJoin h) fortysixthWindow fortysixthOverlap
#print axioms fortysixthJoin
end Erdos287
