module

public import BridgeCore

@[expose] public section

namespace Erdos287
def next5End := bridgeEnd 125233259 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next5Window : intervalExcluded (bridgeP 125233259 126) next5End :=
  interval_power 125233259 126 7 11191 3428
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms next5Window
end Erdos287
