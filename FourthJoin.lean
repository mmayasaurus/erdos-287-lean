module

public import ThirdJoin
public import FourthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fourthOverlap : fourthCut+1 ≤ thirdU+1 := by decide +kernel
theorem fourthExtension : thirdU < fourthU := by decide +kernel
theorem fourthJoin (h : intervalExcluded 2 priorU) : intervalExcluded 2 fourthU :=
  intervalExcluded_join _ _ _ _ (thirdJoin h) fourthWindow fourthOverlap
#print axioms fourthJoin
end Erdos287
