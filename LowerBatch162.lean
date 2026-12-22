module

public import BridgeCore
public import LowerBatch150

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow150 : intervalExcluded (bridgeP 3350999 154) (bridgeEnd 3350999 154) :=
  interval_power 3350999 154 11 1831 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain150 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3350999 154) :=
  intervalExcluded_join _ (bridgeEnd 4056509 152) _ _ lowerChain149 lowerWindow150 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow151 : intervalExcluded (bridgeP 4104593 152) (bridgeEnd 4104593 152) :=
  interval_power 4104593 152 2 2026 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain151 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4104593 152) :=
  intervalExcluded_join _ (bridgeEnd 3350999 154) _ _ lowerChain150 lowerWindow151 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow152 : intervalExcluded (bridgeP 2317691 158) (bridgeEnd 2317691 158) :=
  interval_power 2317691 158 5 1523 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain152 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2317691 158) :=
  intervalExcluded_join _ (bridgeEnd 4104593 152) _ _ lowerChain151 lowerWindow152 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow153 : intervalExcluded (bridgeP 3400739 154) (bridgeEnd 3400739 154) :=
  interval_power 3400739 154 11 1845 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain153 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3400739 154) :=
  intervalExcluded_join _ (bridgeEnd 2317691 158) _ _ lowerChain152 lowerWindow153 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow154 : intervalExcluded (bridgeP 2341127 158) (bridgeEnd 2341127 158) :=
  interval_power 2341127 158 5 1531 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain154 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2341127 158) :=
  intervalExcluded_join _ (bridgeEnd 3400739 154) _ _ lowerChain153 lowerWindow154 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow155 : intervalExcluded (bridgeP 4188161 152) (bridgeEnd 4188161 152) :=
  interval_power 4188161 152 2 2047 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain155 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4188161 152) :=
  intervalExcluded_join _ (bridgeEnd 2341127 158) _ _ lowerChain154 lowerWindow155 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow156 : intervalExcluded (bridgeP 4211693 152) (bridgeEnd 4211693 152) :=
  interval_power 4211693 152 2 2053 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain156 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4211693 152) :=
  intervalExcluded_join _ (bridgeEnd 4188161 152) _ _ lowerChain155 lowerWindow156 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow157 : intervalExcluded (bridgeP 7898567 146) (bridgeEnd 7898567 146) :=
  interval_power 7898567 146 5 2811 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain157 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 7898567 146) :=
  intervalExcluded_join _ (bridgeEnd 4211693 152) _ _ lowerChain156 lowerWindow157 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow158 : intervalExcluded (bridgeP 4263341 152) (bridgeEnd 4263341 152) :=
  interval_power 4263341 152 2 2065 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain158 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4263341 152) :=
  intervalExcluded_join _ (bridgeEnd 7898567 146) _ _ lowerChain157 lowerWindow158 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow159 : intervalExcluded (bridgeP 3518549 154) (bridgeEnd 3518549 154) :=
  interval_power 3518549 154 2 1876 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain159 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3518549 154) :=
  intervalExcluded_join _ (bridgeEnd 4263341 152) _ _ lowerChain158 lowerWindow159 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow160 : intervalExcluded (bridgeP 2423087 158) (bridgeEnd 2423087 158) :=
  interval_power 2423087 158 5 1557 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain160 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2423087 158) :=
  intervalExcluded_join _ (bridgeEnd 3518549 154) _ _ lowerChain159 lowerWindow160 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow161 : intervalExcluded (bridgeP 4313483 152) (bridgeEnd 4313483 152) :=
  interval_power 4313483 152 5 2077 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain161 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4313483 152) :=
  intervalExcluded_join _ (bridgeEnd 2423087 158) _ _ lowerChain160 lowerWindow161 (by decide +kernel)

#print axioms lowerChain161
end Erdos287
