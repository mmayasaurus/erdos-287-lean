module

public import BridgeCore
public import LowerBatch126

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow126 : intervalExcluded (bridgeP 2427059 156) (bridgeEnd 2427059 156) :=
  interval_power 2427059 156 7 1558 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain126 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2427059 156) :=
  intervalExcluded_join _ (bridgeEnd 2927597 154) _ _ lowerChain125 lowerWindow126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow127 : intervalExcluded (bridgeP 2950889 154) (bridgeEnd 2950889 154) :=
  interval_power 2950889 154 2 1718 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain127 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2950889 154) :=
  intervalExcluded_join _ (bridgeEnd 2427059 156) _ _ lowerChain126 lowerWindow127 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow128 : intervalExcluded (bridgeP 4401251 150) (bridgeEnd 4401251 150) :=
  interval_power 4401251 150 5 2098 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain128 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4401251 150) :=
  intervalExcluded_join _ (bridgeEnd 2950889 154) _ _ lowerChain127 lowerWindow128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow129 : intervalExcluded (bridgeP 2975771 154) (bridgeEnd 2975771 154) :=
  interval_power 2975771 154 5 1726 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain129 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2975771 154) :=
  intervalExcluded_join _ (bridgeEnd 4401251 150) _ _ lowerChain128 lowerWindow129 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow130 : intervalExcluded (bridgeP 4445681 150) (bridgeEnd 4445681 150) :=
  interval_power 4445681 150 2 2109 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain130 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4445681 150) :=
  intervalExcluded_join _ (bridgeEnd 2975771 154) _ _ lowerChain129 lowerWindow130 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow131 : intervalExcluded (bridgeP 2491871 156) (bridgeEnd 2491871 156) :=
  interval_power 2491871 156 5 1579 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain131 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2491871 156) :=
  intervalExcluded_join _ (bridgeEnd 4445681 150) _ _ lowerChain130 lowerWindow131 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow132 : intervalExcluded (bridgeP 4488689 150) (bridgeEnd 4488689 150) :=
  interval_power 4488689 150 2 2119 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain132 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4488689 150) :=
  intervalExcluded_join _ (bridgeEnd 2491871 156) _ _ lowerChain131 lowerWindow132 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow133 : intervalExcluded (bridgeP 3697781 152) (bridgeEnd 3697781 152) :=
  interval_power 3697781 152 2 1923 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain133 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3697781 152) :=
  intervalExcluded_join _ (bridgeEnd 4488689 150) _ _ lowerChain132 lowerWindow133 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow134 : intervalExcluded (bridgeP 4537139 150) (bridgeEnd 4537139 150) :=
  interval_power 4537139 150 7 2131 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain134 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4537139 150) :=
  intervalExcluded_join _ (bridgeEnd 3697781 152) _ _ lowerChain133 lowerWindow134 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow135 : intervalExcluded (bridgeP 2540423 156) (bridgeEnd 2540423 156) :=
  interval_power 2540423 156 5 1594 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain135 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2540423 156) :=
  intervalExcluded_join _ (bridgeEnd 4537139 150) _ _ lowerChain134 lowerWindow135 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow136 : intervalExcluded (bridgeP 3758693 152) (bridgeEnd 3758693 152) :=
  interval_power 3758693 152 2 1939 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain136 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3758693 152) :=
  intervalExcluded_join _ (bridgeEnd 2540423 156) _ _ lowerChain135 lowerWindow136 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow137 : intervalExcluded (bridgeP 2571281 156) (bridgeEnd 2571281 156) :=
  interval_power 2571281 156 2 1604 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain137 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2571281 156) :=
  intervalExcluded_join _ (bridgeEnd 3758693 152) _ _ lowerChain136 lowerWindow137 (by decide +kernel)

#print axioms lowerChain137
end Erdos287
