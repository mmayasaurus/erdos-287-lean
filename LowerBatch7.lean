module

public import BridgeCore

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow0 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 112660451 118) :=
  interval_power 112660451 118 5 10615 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain0 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 112660451 118) :=
  lowerWindow0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow1 : intervalExcluded (bridgeP 4081013 144) (bridgeEnd 4081013 144) :=
  interval_power 4081013 144 2 2021 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain1 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4081013 144) :=
  intervalExcluded_join _ (bridgeEnd 112660451 118) _ _ lowerChain0 lowerWindow1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow2 : intervalExcluded (bridgeP 4106279 144) (bridgeEnd 4106279 144) :=
  interval_power 4106279 144 11 2027 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain2 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4106279 144) :=
  intervalExcluded_join _ (bridgeEnd 4081013 144) _ _ lowerChain1 lowerWindow2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow3 : intervalExcluded (bridgeP 4129721 144) (bridgeEnd 4129721 144) :=
  interval_power 4129721 144 2 2033 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain3 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4129721 144) :=
  intervalExcluded_join _ (bridgeEnd 4106279 144) _ _ lowerChain2 lowerWindow3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow4 : intervalExcluded (bridgeP 2260067 150) (bridgeEnd 2260067 150) :=
  interval_power 2260067 150 5 1504 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain4 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2260067 150) :=
  intervalExcluded_join _ (bridgeEnd 4129721 144) _ _ lowerChain3 lowerWindow4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow5 : intervalExcluded (bridgeP 10146809 136) (bridgeEnd 10146809 136) :=
  interval_power 10146809 136 2 3186 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain5 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 10146809 136) :=
  intervalExcluded_join _ (bridgeEnd 2260067 150) _ _ lowerChain4 lowerWindow5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow6 : intervalExcluded (bridgeP 2285249 150) (bridgeEnd 2285249 150) :=
  interval_power 2285249 150 2 1512 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain6 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2285249 150) :=
  intervalExcluded_join _ (bridgeEnd 10146809 136) _ _ lowerChain5 lowerWindow6 (by decide +kernel)

#print axioms lowerChain6
end Erdos287
