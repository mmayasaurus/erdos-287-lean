module

public import BridgeCore
public import LowerBatch7

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow7 : intervalExcluded (bridgeP 2793809 148) (bridgeEnd 2793809 148) :=
  interval_power 2793809 148 2 1672 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain7 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2793809 148) :=
  intervalExcluded_join _ (bridgeEnd 2285249 150) _ _ lowerChain6 lowerWindow7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow8 : intervalExcluded (bridgeP 3441929 146) (bridgeEnd 3441929 146) :=
  interval_power 3441929 146 2 1856 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain8 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3441929 146) :=
  intervalExcluded_join _ (bridgeEnd 2793809 148) _ _ lowerChain7 lowerWindow8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow9 : intervalExcluded (bridgeP 4253393 144) (bridgeEnd 4253393 144) :=
  interval_power 4253393 144 2 2063 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain9 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4253393 144) :=
  intervalExcluded_join _ (bridgeEnd 3441929 146) _ _ lowerChain8 lowerWindow9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow10 : intervalExcluded (bridgeP 3476357 146) (bridgeEnd 3476357 146) :=
  interval_power 3476357 146 2 1865 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain10 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3476357 146) :=
  intervalExcluded_join _ (bridgeEnd 4253393 144) _ _ lowerChain9 lowerWindow10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow11 : intervalExcluded (bridgeP 3496487 146) (bridgeEnd 3496487 146) :=
  interval_power 3496487 146 5 1870 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain11 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3496487 146) :=
  intervalExcluded_join _ (bridgeEnd 3476357 146) _ _ lowerChain10 lowerWindow11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow12 : intervalExcluded (bridgeP 2873933 148) (bridgeEnd 2873933 148) :=
  interval_power 2873933 148 2 1696 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain12 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2873933 148) :=
  intervalExcluded_join _ (bridgeEnd 3496487 146) _ _ lowerChain11 lowerWindow12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow13 : intervalExcluded (bridgeP 4360649 144) (bridgeEnd 4360649 144) :=
  interval_power 4360649 144 2 2089 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain13 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4360649 144) :=
  intervalExcluded_join _ (bridgeEnd 2873933 148) _ _ lowerChain12 lowerWindow13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow14 : intervalExcluded (bridgeP 2390117 150) (bridgeEnd 2390117 150) :=
  interval_power 2390117 150 2 1547 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain14 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2390117 150) :=
  intervalExcluded_join _ (bridgeEnd 4360649 144) _ _ lowerChain13 lowerWindow14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow15 : intervalExcluded (bridgeP 2929961 148) (bridgeEnd 2929961 148) :=
  interval_power 2929961 148 2 1712 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain15 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2929961 148) :=
  intervalExcluded_join _ (bridgeEnd 2390117 150) _ _ lowerChain14 lowerWindow15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow16 : intervalExcluded (bridgeP 2421311 150) (bridgeEnd 2421311 150) :=
  interval_power 2421311 150 5 1557 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain16 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2421311 150) :=
  intervalExcluded_join _ (bridgeEnd 2929961 148) _ _ lowerChain15 lowerWindow16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow17 : intervalExcluded (bridgeP 4465301 144) (bridgeEnd 4465301 144) :=
  interval_power 4465301 144 2 2114 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain17 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4465301 144) :=
  intervalExcluded_join _ (bridgeEnd 2421311 150) _ _ lowerChain16 lowerWindow17 (by decide +kernel)

#print axioms lowerChain17
end Erdos287
