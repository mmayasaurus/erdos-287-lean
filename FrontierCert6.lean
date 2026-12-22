module

public import BridgeCore

@[expose] public section

namespace Erdos287
def next6End := bridgeEnd 126183917 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next6Window : intervalExcluded (bridgeP 126183917 126) next6End :=
  interval_power 126183917 126 5 11234 3429
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms next6Window
end Erdos287
