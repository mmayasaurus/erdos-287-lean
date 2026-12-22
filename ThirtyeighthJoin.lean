module

public import ThirtyeighthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def thirtyseventhInput : Nat := 173*((2*(375375624896551566*2^3492+1)-1)/64)
theorem thirtyeighthOverlap : thirtyeighthCut+1 ≤ thirtyseventhInput+1 := by decide +kernel
theorem thirtyeighthExtension : thirtyseventhInput < thirtyeighthU := by decide +kernel
theorem thirtyeighthJoin (h : intervalExcluded 2 thirtyseventhInput) : intervalExcluded 2 thirtyeighthU :=
  intervalExcluded_join _ _ _ _ h thirtyeighthWindow thirtyeighthOverlap
#print axioms thirtyeighthJoin
end Erdos287
