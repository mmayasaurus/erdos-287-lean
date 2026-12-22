module

public import SixthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fifthInput : Nat := 173*((2*(399750454347*2^3466+1)-1)/64)
theorem sixthOverlap : sixthCut+1 ≤ fifthInput+1 := by decide +kernel
theorem sixthExtension : fifthInput < sixthU := by decide +kernel
theorem sixthJoin (h : intervalExcluded 2 fifthInput) : intervalExcluded 2 sixthU :=
  intervalExcluded_join _ _ _ _ h sixthWindow sixthOverlap
#print axioms sixthJoin
end Erdos287
