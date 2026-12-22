module

public import BridgeCore
public import LowerBatch18

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow18 : intervalExcluded (bridgeP 4495721 144) (bridgeEnd 4495721 144) :=
  interval_power 4495721 144 2 2121 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain18 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4495721 144) :=
  intervalExcluded_join _ (bridgeEnd 4465301 144) _ _ lowerChain17 lowerWindow18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow19 : intervalExcluded (bridgeP 3674537 146) (bridgeEnd 3674537 146) :=
  interval_power 3674537 146 2 1917 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain19 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3674537 146) :=
  intervalExcluded_join _ (bridgeEnd 4495721 144) _ _ lowerChain18 lowerWindow19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow20 : intervalExcluded (bridgeP 3694637 146) (bridgeEnd 3694637 146) :=
  interval_power 3694637 146 2 1923 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain20 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3694637 146) :=
  intervalExcluded_join _ (bridgeEnd 3674537 146) _ _ lowerChain19 lowerWindow20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow21 : intervalExcluded (bridgeP 3711401 146) (bridgeEnd 3711401 146) :=
  interval_power 3711401 146 2 1927 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain21 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3711401 146) :=
  intervalExcluded_join _ (bridgeEnd 3694637 146) _ _ lowerChain20 lowerWindow21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow22 : intervalExcluded (bridgeP 4599533 144) (bridgeEnd 4599533 144) :=
  interval_power 4599533 144 2 2145 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain22 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4599533 144) :=
  intervalExcluded_join _ (bridgeEnd 3711401 146) _ _ lowerChain21 lowerWindow22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow23 : intervalExcluded (bridgeP 3062921 148) (bridgeEnd 3062921 148) :=
  interval_power 3062921 148 2 1751 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain23 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3062921 148) :=
  intervalExcluded_join _ (bridgeEnd 4599533 144) _ _ lowerChain22 lowerWindow23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow24 : intervalExcluded (bridgeP 3778469 146) (bridgeEnd 3778469 146) :=
  interval_power 3778469 146 2 1944 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain24 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3778469 146) :=
  intervalExcluded_join _ (bridgeEnd 3062921 148) _ _ lowerChain23 lowerWindow24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow25 : intervalExcluded (bridgeP 4679009 144) (bridgeEnd 4679009 144) :=
  interval_power 4679009 144 2 2164 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain25 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4679009 144) :=
  intervalExcluded_join _ (bridgeEnd 3778469 146) _ _ lowerChain24 lowerWindow25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow26 : intervalExcluded (bridgeP 11530529 136) (bridgeEnd 11530529 136) :=
  interval_power 11530529 136 2 3396 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain26 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 11530529 136) :=
  intervalExcluded_join _ (bridgeEnd 4679009 144) _ _ lowerChain25 lowerWindow26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow27 : intervalExcluded (bridgeP 3825329 146) (bridgeEnd 3825329 146) :=
  interval_power 3825329 146 2 1956 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain27 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3825329 146) :=
  intervalExcluded_join _ (bridgeEnd 11530529 136) _ _ lowerChain26 lowerWindow27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow28 : intervalExcluded (bridgeP 4744373 144) (bridgeEnd 4744373 144) :=
  interval_power 4744373 144 2 2179 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain28 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4744373 144) :=
  intervalExcluded_join _ (bridgeEnd 3825329 146) _ _ lowerChain27 lowerWindow28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow29 : intervalExcluded (bridgeP 4775909 144) (bridgeEnd 4775909 144) :=
  interval_power 4775909 144 2 2186 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain29 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4775909 144) :=
  intervalExcluded_join _ (bridgeEnd 4744373 144) _ _ lowerChain28 lowerWindow29 (by decide +kernel)

#print axioms lowerChain29
end Erdos287
