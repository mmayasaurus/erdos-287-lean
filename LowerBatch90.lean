module

public import BridgeCore
public import LowerBatch78

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow78 : intervalExcluded (bridgeP 2771801 152) (bridgeEnd 2771801 152) :=
  interval_power 2771801 152 2 1665 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain78 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2771801 152) :=
  intervalExcluded_join _ (bridgeEnd 4107329 148) _ _ lowerChain77 lowerWindow78 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow79 : intervalExcluded (bridgeP 3390587 150) (bridgeEnd 3390587 150) :=
  interval_power 3390587 150 5 1842 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain79 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3390587 150) :=
  intervalExcluded_join _ (bridgeEnd 2771801 152) _ _ lowerChain78 lowerWindow79 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow80 : intervalExcluded (bridgeP 2799989 152) (bridgeEnd 2799989 152) :=
  interval_power 2799989 152 2 1674 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain80 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2799989 152) :=
  intervalExcluded_join _ (bridgeEnd 3390587 150) _ _ lowerChain79 lowerWindow80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow81 : intervalExcluded (bridgeP 2813969 152) (bridgeEnd 2813969 152) :=
  interval_power 2813969 152 2 1678 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain81 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2813969 152) :=
  intervalExcluded_join _ (bridgeEnd 2799989 152) _ _ lowerChain80 lowerWindow81 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow82 : intervalExcluded (bridgeP 3447551 150) (bridgeEnd 3447551 150) :=
  interval_power 3447551 150 5 1857 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain82 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3447551 150) :=
  intervalExcluded_join _ (bridgeEnd 2813969 152) _ _ lowerChain81 lowerWindow82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow83 : intervalExcluded (bridgeP 4232819 148) (bridgeEnd 4232819 148) :=
  interval_power 4232819 148 7 2058 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain83 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4232819 148) :=
  intervalExcluded_join _ (bridgeEnd 3447551 150) _ _ lowerChain82 lowerWindow83 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow84 : intervalExcluded (bridgeP 2858633 152) (bridgeEnd 2858633 152) :=
  interval_power 2858633 152 2 1691 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain84 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2858633 152) :=
  intervalExcluded_join _ (bridgeEnd 4232819 148) _ _ lowerChain83 lowerWindow84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow85 : intervalExcluded (bridgeP 2876453 152) (bridgeEnd 2876453 152) :=
  interval_power 2876453 152 2 1697 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain85 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2876453 152) :=
  intervalExcluded_join _ (bridgeEnd 2858633 152) _ _ lowerChain84 lowerWindow85 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow86 : intervalExcluded (bridgeP 2384381 154) (bridgeEnd 2384381 154) :=
  interval_power 2384381 154 2 1545 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain86 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2384381 154) :=
  intervalExcluded_join _ (bridgeEnd 2876453 152) _ _ lowerChain85 lowerWindow86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow87 : intervalExcluded (bridgeP 2906213 152) (bridgeEnd 2906213 152) :=
  interval_power 2906213 152 2 1705 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain87 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2906213 152) :=
  intervalExcluded_join _ (bridgeEnd 2384381 154) _ _ lowerChain86 lowerWindow87 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow88 : intervalExcluded (bridgeP 4349549 148) (bridgeEnd 4349549 148) :=
  interval_power 4349549 148 2 2086 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain88 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4349549 148) :=
  intervalExcluded_join _ (bridgeEnd 2906213 152) _ _ lowerChain87 lowerWindow88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow89 : intervalExcluded (bridgeP 4365533 148) (bridgeEnd 4365533 148) :=
  interval_power 4365533 148 2 2090 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain89 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4365533 148) :=
  intervalExcluded_join _ (bridgeEnd 4349549 148) _ _ lowerChain88 lowerWindow89 (by decide +kernel)

#print axioms lowerChain89
end Erdos287
