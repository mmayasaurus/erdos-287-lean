module

public import FortyfourthCandidate
public import FortythirdJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortyfourthOverlap : fortyfourthCut+1 ≤ fortythirdU+1 := by decide +kernel
theorem fortyfourthExtension : fortythirdU < fortyfourthU := by decide +kernel
theorem fortyfourthJoin (h : intervalExcluded 2 fortysecondInput) : intervalExcluded 2 fortyfourthU :=
  intervalExcluded_join _ _ _ _ (fortythirdJoin h) fortyfourthWindow fortyfourthOverlap
#print axioms fortyfourthJoin
end Erdos287
