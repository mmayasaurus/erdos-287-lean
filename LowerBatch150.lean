module

public import BridgeCore
public import LowerBatch138

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow138 : intervalExcluded (bridgeP 3805499 152) (bridgeEnd 3805499 152) :=
  interval_power 3805499 152 11 1951 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain138 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3805499 152) :=
  intervalExcluded_join _ (bridgeEnd 2571281 156) _ _ lowerChain137 lowerWindow138 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow139 : intervalExcluded (bridgeP 3147971 154) (bridgeEnd 3147971 154) :=
  interval_power 3147971 154 5 1775 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain139 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3147971 154) :=
  intervalExcluded_join _ (bridgeEnd 3805499 152) _ _ lowerChain138 lowerWindow139 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow140 : intervalExcluded (bridgeP 4708421 150) (bridgeEnd 4708421 150) :=
  interval_power 4708421 150 2 2170 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain140 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4708421 150) :=
  intervalExcluded_join _ (bridgeEnd 3147971 154) _ _ lowerChain139 lowerWindow140 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow141 : intervalExcluded (bridgeP 3187241 154) (bridgeEnd 3187241 154) :=
  interval_power 3187241 154 2 1786 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain141 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3187241 154) :=
  intervalExcluded_join _ (bridgeEnd 4708421 150) _ _ lowerChain140 lowerWindow141 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow142 : intervalExcluded (bridgeP 3900509 152) (bridgeEnd 3900509 152) :=
  interval_power 3900509 152 2 1975 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain142 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3900509 152) :=
  intervalExcluded_join _ (bridgeEnd 3187241 154) _ _ lowerChain141 lowerWindow142 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow143 : intervalExcluded (bridgeP 3220289 154) (bridgeEnd 3220289 154) :=
  interval_power 3220289 154 2 1795 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain143 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3220289 154) :=
  intervalExcluded_join _ (bridgeEnd 3900509 152) _ _ lowerChain142 lowerWindow143 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow144 : intervalExcluded (bridgeP 4820681 150) (bridgeEnd 4820681 150) :=
  interval_power 4820681 150 2 2196 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain144 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4820681 150) :=
  intervalExcluded_join _ (bridgeEnd 3220289 154) _ _ lowerChain143 lowerWindow144 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow145 : intervalExcluded (bridgeP 3261437 154) (bridgeEnd 3261437 154) :=
  interval_power 3261437 154 2 1806 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain145 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3261437 154) :=
  intervalExcluded_join _ (bridgeEnd 4820681 150) _ _ lowerChain144 lowerWindow145 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow146 : intervalExcluded (bridgeP 2710241 156) (bridgeEnd 2710241 156) :=
  interval_power 2710241 156 2 1647 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain146 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2710241 156) :=
  intervalExcluded_join _ (bridgeEnd 3261437 154) _ _ lowerChain145 lowerWindow146 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow147 : intervalExcluded (bridgeP 4901801 150) (bridgeEnd 4901801 150) :=
  interval_power 4901801 150 2 2215 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain147 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4901801 150) :=
  intervalExcluded_join _ (bridgeEnd 2710241 156) _ _ lowerChain146 lowerWindow147 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow148 : intervalExcluded (bridgeP 4033451 152) (bridgeEnd 4033451 152) :=
  interval_power 4033451 152 5 2009 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain148 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4033451 152) :=
  intervalExcluded_join _ (bridgeEnd 4901801 150) _ _ lowerChain147 lowerWindow148 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow149 : intervalExcluded (bridgeP 4056509 152) (bridgeEnd 4056509 152) :=
  interval_power 4056509 152 2 2015 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain149 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4056509 152) :=
  intervalExcluded_join _ (bridgeEnd 4033451 152) _ _ lowerChain148 lowerWindow149 (by decide +kernel)

#print axioms lowerChain149
end Erdos287
