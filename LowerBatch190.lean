module

public import BridgeCore
public import LowerBatch186

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow186 : intervalExcluded (bridgeP 4886639 152) (bridgeEnd 4886639 152) :=
  interval_power 4886639 152 17 2211 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain186 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4886639 152) :=
  intervalExcluded_join _ (bridgeEnd 2728841 158) _ _ lowerChain185 lowerWindow186 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow187 : intervalExcluded (bridgeP 2747441 158) (bridgeEnd 2747441 158) :=
  interval_power 2747441 158 2 1658 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain187 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2747441 158) :=
  intervalExcluded_join _ (bridgeEnd 4886639 152) _ _ lowerChain186 lowerWindow187 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow188 : intervalExcluded (bridgeP 2761481 158) (bridgeEnd 2761481 158) :=
  interval_power 2761481 158 2 1662 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain188 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2761481 158) :=
  intervalExcluded_join _ (bridgeEnd 2747441 158) _ _ lowerChain187 lowerWindow188 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow189 : intervalExcluded (bridgeP 2309693 160) (bridgeEnd 2309693 160) :=
  interval_power 2309693 160 2 1520 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain189 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2309693 160) :=
  intervalExcluded_join _ (bridgeEnd 2761481 158) _ _ lowerChain188 lowerWindow189 (by decide +kernel)

#print axioms lowerChain189
end Erdos287
