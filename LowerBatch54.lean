module

public import BridgeCore
public import LowerBatch42

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow42 : intervalExcluded (bridgeP 2787299 150) (bridgeEnd 2787299 150) :=
  interval_power 2787299 150 7 1670 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain42 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2787299 150) :=
  intervalExcluded_join _ (bridgeEnd 2281001 152) _ _ lowerChain41 lowerWindow42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow43 : intervalExcluded (bridgeP 2798129 150) (bridgeEnd 2798129 150) :=
  interval_power 2798129 150 2 1673 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain43 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2798129 150) :=
  intervalExcluded_join _ (bridgeEnd 2787299 150) _ _ lowerChain42 lowerWindow43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow44 : intervalExcluded (bridgeP 3434129 148) (bridgeEnd 3434129 148) :=
  interval_power 3434129 148 2 1854 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain44 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3434129 148) :=
  intervalExcluded_join _ (bridgeEnd 2798129 150) _ _ lowerChain43 lowerWindow44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow45 : intervalExcluded (bridgeP 2326799 152) (bridgeEnd 2326799 152) :=
  interval_power 2326799 152 23 1526 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain45 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2326799 152) :=
  intervalExcluded_join _ (bridgeEnd 3434129 148) _ _ lowerChain44 lowerWindow45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow46 : intervalExcluded (bridgeP 4260107 146) (bridgeEnd 4260107 146) :=
  interval_power 4260107 146 5 2065 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain46 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4260107 146) :=
  intervalExcluded_join _ (bridgeEnd 2326799 152) _ _ lowerChain45 lowerWindow46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow47 : intervalExcluded (bridgeP 4280009 146) (bridgeEnd 4280009 146) :=
  interval_power 4280009 146 2 2069 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain47 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4280009 146) :=
  intervalExcluded_join _ (bridgeEnd 4260107 146) _ _ lowerChain46 lowerWindow47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow48 : intervalExcluded (bridgeP 4303337 146) (bridgeEnd 4303337 146) :=
  interval_power 4303337 146 2 2075 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain48 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4303337 146) :=
  intervalExcluded_join _ (bridgeEnd 4280009 146) _ _ lowerChain47 lowerWindow48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow49 : intervalExcluded (bridgeP 4328711 146) (bridgeEnd 4328711 146) :=
  interval_power 4328711 146 5 2081 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain49 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4328711 146) :=
  intervalExcluded_join _ (bridgeEnd 4303337 146) _ _ lowerChain48 lowerWindow49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow50 : intervalExcluded (bridgeP 2902397 150) (bridgeEnd 2902397 150) :=
  interval_power 2902397 150 2 1704 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain50 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2902397 150) :=
  intervalExcluded_join _ (bridgeEnd 4328711 146) _ _ lowerChain49 lowerWindow50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow51 : intervalExcluded (bridgeP 4373399 146) (bridgeEnd 4373399 146) :=
  interval_power 4373399 146 11 2092 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain51 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4373399 146) :=
  intervalExcluded_join _ (bridgeEnd 2902397 150) _ _ lowerChain50 lowerWindow51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow52 : intervalExcluded (bridgeP 2935109 150) (bridgeEnd 2935109 150) :=
  interval_power 2935109 150 2 1714 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain52 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2935109 150) :=
  intervalExcluded_join _ (bridgeEnd 4373399 146) _ _ lowerChain51 lowerWindow52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow53 : intervalExcluded (bridgeP 3601523 148) (bridgeEnd 3601523 148) :=
  interval_power 3601523 148 5 1898 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain53 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3601523 148) :=
  intervalExcluded_join _ (bridgeEnd 2935109 150) _ _ lowerChain52 lowerWindow53 (by decide +kernel)

#print axioms lowerChain53
end Erdos287
