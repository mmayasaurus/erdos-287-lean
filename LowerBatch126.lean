module

public import BridgeCore
public import LowerBatch114

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow114 : intervalExcluded (bridgeP 2747447 154) (bridgeEnd 2747447 154) :=
  interval_power 2747447 154 5 1658 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain114 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2747447 154) :=
  intervalExcluded_join _ (bridgeEnd 2739437 154) _ _ lowerChain113 lowerWindow114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow115 : intervalExcluded (bridgeP 4093307 150) (bridgeEnd 4093307 150) :=
  interval_power 4093307 150 5 2024 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain115 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4093307 150) :=
  intervalExcluded_join _ (bridgeEnd 2747447 154) _ _ lowerChain114 lowerWindow115 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow116 : intervalExcluded (bridgeP 3372371 152) (bridgeEnd 3372371 152) :=
  interval_power 3372371 152 5 1837 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain116 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3372371 152) :=
  intervalExcluded_join _ (bridgeEnd 4093307 150) _ _ lowerChain115 lowerWindow116 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow117 : intervalExcluded (bridgeP 3392951 152) (bridgeEnd 3392951 152) :=
  interval_power 3392951 152 5 1842 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain117 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3392951 152) :=
  intervalExcluded_join _ (bridgeEnd 3372371 152) _ _ lowerChain116 lowerWindow117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow118 : intervalExcluded (bridgeP 4164551 150) (bridgeEnd 4164551 150) :=
  interval_power 4164551 150 5 2041 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain118 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4164551 150) :=
  intervalExcluded_join _ (bridgeEnd 3392951 152) _ _ lowerChain117 lowerWindow118 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow119 : intervalExcluded (bridgeP 9836627 142) (bridgeEnd 9836627 142) :=
  interval_power 9836627 142 5 3137 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain119 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 9836627 142) :=
  intervalExcluded_join _ (bridgeEnd 4164551 150) _ _ lowerChain118 lowerWindow119 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow120 : intervalExcluded (bridgeP 3451859 152) (bridgeEnd 3451859 152) :=
  interval_power 3451859 152 23 1858 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain120 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3451859 152) :=
  intervalExcluded_join _ (bridgeEnd 9836627 142) _ _ lowerChain119 lowerWindow120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow121 : intervalExcluded (bridgeP 2857469 154) (bridgeEnd 2857469 154) :=
  interval_power 2857469 154 2 1691 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain121 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2857469 154) :=
  intervalExcluded_join _ (bridgeEnd 3451859 152) _ _ lowerChain120 lowerWindow121 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow122 : intervalExcluded (bridgeP 4263641 150) (bridgeEnd 4263641 150) :=
  interval_power 4263641 150 2 2065 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain122 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4263641 150) :=
  intervalExcluded_join _ (bridgeEnd 2857469 154) _ _ lowerChain121 lowerWindow122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow123 : intervalExcluded (bridgeP 2392343 156) (bridgeEnd 2392343 156) :=
  interval_power 2392343 156 5 1547 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain123 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2392343 156) :=
  intervalExcluded_join _ (bridgeEnd 4263641 150) _ _ lowerChain122 lowerWindow123 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow124 : intervalExcluded (bridgeP 3533693 152) (bridgeEnd 3533693 152) :=
  interval_power 3533693 152 2 1880 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain124 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3533693 152) :=
  intervalExcluded_join _ (bridgeEnd 2392343 156) _ _ lowerChain123 lowerWindow124 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow125 : intervalExcluded (bridgeP 2927597 154) (bridgeEnd 2927597 154) :=
  interval_power 2927597 154 2 1712 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain125 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2927597 154) :=
  intervalExcluded_join _ (bridgeEnd 3533693 152) _ _ lowerChain124 lowerWindow125 (by decide +kernel)

#print axioms lowerChain125
end Erdos287
