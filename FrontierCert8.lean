module

public import BridgeCore

@[expose] public section

namespace Erdos287
def next8End := bridgeEnd 128084381 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next8Window : intervalExcluded (bridgeP 128084381 126) next8End :=
  interval_power 128084381 126 5 11318 3432
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms next8Window
end Erdos287
