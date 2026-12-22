module

public import FortythirdCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def fortysecondInput : Nat := 173*((2*(26452502346099897*2^3503+1)-1)/64)
theorem fortythirdOverlap : fortythirdCut+1 ≤ fortysecondInput+1 := by decide +kernel
theorem fortythirdExtension : fortysecondInput < fortythirdU := by decide +kernel
theorem fortythirdJoin (h : intervalExcluded 2 fortysecondInput) : intervalExcluded 2 fortythirdU :=
  intervalExcluded_join _ _ _ _ h fortythirdWindow fortythirdOverlap
#print axioms fortythirdJoin
end Erdos287
