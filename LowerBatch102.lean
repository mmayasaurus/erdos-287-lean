module

public import BridgeCore
public import LowerBatch90

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow90 : intervalExcluded (bridgeP 6701603 144) (bridgeEnd 6701603 144) :=
  interval_power 6701603 144 5 2589 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain90 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 6701603 144) :=
  intervalExcluded_join _ (bridgeEnd 4365533 148) _ _ lowerChain89 lowerWindow90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow91 : intervalExcluded (bridgeP 4415813 148) (bridgeEnd 4415813 148) :=
  interval_power 4415813 148 2 2102 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain91 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4415813 148) :=
  intervalExcluded_join _ (bridgeEnd 6701603 144) _ _ lowerChain90 lowerWindow91 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow92 : intervalExcluded (bridgeP 2457317 154) (bridgeEnd 2457317 154) :=
  interval_power 2457317 154 2 1568 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain92 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2457317 154) :=
  intervalExcluded_join _ (bridgeEnd 4415813 148) _ _ lowerChain91 lowerWindow92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow93 : intervalExcluded (bridgeP 3651839 150) (bridgeEnd 3651839 150) :=
  interval_power 3651839 150 11 1911 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain93 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3651839 150) :=
  intervalExcluded_join _ (bridgeEnd 2457317 154) _ _ lowerChain92 lowerWindow93 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow94 : intervalExcluded (bridgeP 3014573 152) (bridgeEnd 3014573 152) :=
  interval_power 3014573 152 2 1737 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain94 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3014573 152) :=
  intervalExcluded_join _ (bridgeEnd 3651839 150) _ _ lowerChain93 lowerWindow94 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow95 : intervalExcluded (bridgeP 4524059 148) (bridgeEnd 4524059 148) :=
  interval_power 4524059 148 11 2127 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain95 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4524059 148) :=
  intervalExcluded_join _ (bridgeEnd 3014573 152) _ _ lowerChain94 lowerWindow95 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow96 : intervalExcluded (bridgeP 3046991 152) (bridgeEnd 3046991 152) :=
  interval_power 3046991 152 5 1746 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain96 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3046991 152) :=
  intervalExcluded_join _ (bridgeEnd 4524059 148) _ _ lowerChain95 lowerWindow96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow97 : intervalExcluded (bridgeP 3063803 152) (bridgeEnd 3063803 152) :=
  interval_power 3063803 152 5 1751 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain97 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3063803 152) :=
  intervalExcluded_join _ (bridgeEnd 3046991 152) _ _ lowerChain96 lowerWindow97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow98 : intervalExcluded (bridgeP 3758609 150) (bridgeEnd 3758609 150) :=
  interval_power 3758609 150 2 1939 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain98 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3758609 150) :=
  intervalExcluded_join _ (bridgeEnd 3063803 152) _ _ lowerChain97 lowerWindow98 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow99 : intervalExcluded (bridgeP 4634501 148) (bridgeEnd 4634501 148) :=
  interval_power 4634501 148 2 2153 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain99 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4634501 148) :=
  intervalExcluded_join _ (bridgeEnd 3758609 150) _ _ lowerChain98 lowerWindow99 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow100 : intervalExcluded (bridgeP 4647413 148) (bridgeEnd 4647413 148) :=
  interval_power 4647413 148 2 2156 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain100 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4647413 148) :=
  intervalExcluded_join _ (bridgeEnd 4634501 148) _ _ lowerChain99 lowerWindow100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow101 : intervalExcluded (bridgeP 11177759 140) (bridgeEnd 11177759 140) :=
  interval_power 11177759 140 19 3344 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain101 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 11177759 140) :=
  intervalExcluded_join _ (bridgeEnd 4647413 148) _ _ lowerChain100 lowerWindow101 (by decide +kernel)

#print axioms lowerChain101
end Erdos287
