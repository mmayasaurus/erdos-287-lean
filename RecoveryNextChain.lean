module

public import Recovery4Bridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem recoveryNextWindow : intervalExcluded (recovery3Z+2) recovery4U :=
  intervalExcluded_join _ _ _ _ recovery3Verified recovery4Verified recovery4Overlap
theorem recoveryNextJoin (prior : intervalExcluded 2 (8*(1122169595 * 2^1717 + 1)^2/3)) :
    intervalExcluded 2 recovery4U :=
  recovery4Join (recovery3Join prior)
#print axioms recoveryNextWindow
#print axioms recoveryNextJoin
end Erdos287
