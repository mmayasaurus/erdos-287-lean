module

public import FreshCandidate
public import NextCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def inputU : Nat := 2718*(1219463120*2^1719+1)^2/1000
theorem directOverlap1 : freshCut+1 ≤ inputU+1 := by decide +kernel
theorem directOverlap2 : nextCut+1 ≤ freshU+1 := by decide +kernel
theorem directExtends : inputU < nextU := by decide +kernel
theorem directJoin (h : intervalExcluded 2 inputU) : intervalExcluded 2 nextU :=
  intervalExcluded_join _ _ _ _ (intervalExcluded_join _ _ _ _ h freshWindow directOverlap1)
    nextReflectedWindow directOverlap2
#print axioms directJoin
end Erdos287
