module

public import BridgeCore

@[expose] public section

namespace Erdos287
def next4End := bridgeEnd 124294847 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next4Window : intervalExcluded (bridgeP 124294847 126) next4End :=
  interval_power 124294847 126 5 11149 3426
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms next4Window
end Erdos287
