module

public import BridgeCore

@[expose] public section

namespace Erdos287
def next7End := bridgeEnd 127168487 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next7Window : intervalExcluded (bridgeP 127168487 126) next7End :=
  interval_power 127168487 126 5 11277 3431
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms next7Window
end Erdos287
