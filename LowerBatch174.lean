module

public import BridgeCore
public import LowerBatch162

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow162 : intervalExcluded (bridgeP 8101151 146) (bridgeEnd 8101151 146) :=
  interval_power 8101151 146 5 2847 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain162 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 8101151 146) :=
  intervalExcluded_join _ (bridgeEnd 4313483 152) _ _ lowerChain161 lowerWindow162 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow163 : intervalExcluded (bridgeP 2953859 156) (bridgeEnd 2953859 156) :=
  interval_power 2953859 156 19 1719 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain163 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2953859 156) :=
  intervalExcluded_join _ (bridgeEnd 8101151 146) _ _ lowerChain162 lowerWindow163 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow164 : intervalExcluded (bridgeP 4381541 152) (bridgeEnd 4381541 152) :=
  interval_power 4381541 152 2 2094 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain164 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4381541 152) :=
  intervalExcluded_join _ (bridgeEnd 2953859 156) _ _ lowerChain163 lowerWindow164 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow165 : intervalExcluded (bridgeP 2976689 156) (bridgeEnd 2976689 156) :=
  interval_power 2976689 156 2 1726 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain165 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2976689 156) :=
  intervalExcluded_join _ (bridgeEnd 4381541 152) _ _ lowerChain164 lowerWindow165 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow166 : intervalExcluded (bridgeP 2992679 156) (bridgeEnd 2992679 156) :=
  interval_power 2992679 156 7 1730 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain166 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2992679 156) :=
  intervalExcluded_join _ (bridgeEnd 2976689 156) _ _ lowerChain165 lowerWindow166 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow167 : intervalExcluded (bridgeP 3005339 156) (bridgeEnd 3005339 156) :=
  interval_power 3005339 156 19 1734 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain167 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3005339 156) :=
  intervalExcluded_join _ (bridgeEnd 2992679 156) _ _ lowerChain166 lowerWindow167 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow168 : intervalExcluded (bridgeP 2504807 158) (bridgeEnd 2504807 158) :=
  interval_power 2504807 158 5 1583 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain168 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2504807 158) :=
  intervalExcluded_join _ (bridgeEnd 3005339 156) _ _ lowerChain167 lowerWindow168 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow169 : intervalExcluded (bridgeP 4486829 152) (bridgeEnd 4486829 152) :=
  interval_power 4486829 152 2 2119 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain169 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4486829 152) :=
  intervalExcluded_join _ (bridgeEnd 2504807 158) _ _ lowerChain168 lowerWindow169 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow170 : intervalExcluded (bridgeP 10509563 144) (bridgeEnd 10509563 144) :=
  interval_power 10509563 144 5 3242 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain170 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 10509563 144) :=
  intervalExcluded_join _ (bridgeEnd 4486829 152) _ _ lowerChain169 lowerWindow170 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow171 : intervalExcluded (bridgeP 2545619 158) (bridgeEnd 2545619 158) :=
  interval_power 2545619 158 13 1596 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain171 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2545619 158) :=
  intervalExcluded_join _ (bridgeEnd 10509563 144) _ _ lowerChain170 lowerWindow171 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow172 : intervalExcluded (bridgeP 2557691 158) (bridgeEnd 2557691 158) :=
  interval_power 2557691 158 5 1600 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain172 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2557691 158) :=
  intervalExcluded_join _ (bridgeEnd 2545619 158) _ _ lowerChain171 lowerWindow172 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow173 : intervalExcluded (bridgeP 2570717 158) (bridgeEnd 2570717 158) :=
  interval_power 2570717 158 2 1604 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain173 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2570717 158) :=
  intervalExcluded_join _ (bridgeEnd 2557691 158) _ _ lowerChain172 lowerWindow173 (by decide +kernel)

#print axioms lowerChain173
end Erdos287
