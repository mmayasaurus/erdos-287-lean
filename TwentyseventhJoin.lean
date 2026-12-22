module

public import TwentyseventhCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def twentysixthInput : Nat := 173*((2*(1666781496522*2^3494+1)-1)/64)
theorem twentyseventhOverlap : twentyseventhCut+1 ≤ twentysixthInput+1 := by decide +kernel
theorem twentyseventhExtension : twentysixthInput < twentyseventhU := by decide +kernel
theorem twentyseventhJoin (h : intervalExcluded 2 twentysixthInput) : intervalExcluded 2 twentyseventhU :=
  intervalExcluded_join _ _ _ _ h twentyseventhWindow twentyseventhOverlap
#print axioms twentyseventhJoin
end Erdos287
