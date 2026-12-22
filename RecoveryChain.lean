module

public import Recovery2Bridge

@[expose] public section


namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem recoveryCombinedWindow : intervalExcluded (recovery1Z+2) recovery2U :=
  intervalExcluded_join _ _ _ _ recovery1Verified recovery2Verified recovery2Overlap

theorem recoveryCombinedJoin
    (prior : intervalExcluded 2 (8*(1687029116 * 2^1715 + 1)^2/3)) :
    intervalExcluded 2 recovery2U :=
  recovery2Join (recovery1Join prior)

#print axioms recoveryCombinedWindow
#print axioms recoveryCombinedJoin
end Erdos287
