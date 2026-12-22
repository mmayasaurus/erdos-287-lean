module

public import TenthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def ninthInput : Nat := 173*((2*(20839483158*2^3476+1)-1)/64)
theorem tenthOverlap : tenthCut+1 ≤ ninthInput+1 := by decide +kernel
theorem tenthExtension : ninthInput < tenthU := by decide +kernel
theorem tenthJoin (h : intervalExcluded 2 ninthInput) : intervalExcluded 2 tenthU :=
  intervalExcluded_join _ _ _ _ h tenthWindow tenthOverlap
#print axioms tenthJoin
end Erdos287
