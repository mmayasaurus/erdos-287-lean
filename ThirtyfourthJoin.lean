module

public import ThirtyfourthCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def thirtythirdInput : Nat := 173*((2*(112491973083964803*2^3488+1)-1)/64)
theorem thirtyfourthOverlap : thirtyfourthCut+1 ≤ thirtythirdInput+1 := by decide +kernel
theorem thirtyfourthExtension : thirtythirdInput < thirtyfourthU := by decide +kernel
theorem thirtyfourthJoin (h : intervalExcluded 2 thirtythirdInput) : intervalExcluded 2 thirtyfourthU :=
  intervalExcluded_join _ _ _ _ h thirtyfourthWindow thirtyfourthOverlap
#print axioms thirtyfourthJoin
end Erdos287
