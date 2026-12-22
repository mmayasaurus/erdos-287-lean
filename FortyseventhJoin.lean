module

public import FortyseventhCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def fortysixthInput : Nat := 173*((2*(88269627832320726*2^3507+1)-1)/64)
theorem fortyseventhOverlap : fortyseventhCut+1 ≤ fortysixthInput+1 := by decide +kernel
theorem fortyseventhExtension : fortysixthInput < fortyseventhU := by decide +kernel
theorem fortyseventhJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fortyseventhU :=
  intervalExcluded_join _ _ _ _ h fortyseventhWindow fortyseventhOverlap
#print axioms fortyseventhJoin
end Erdos287
