module

public import BridgeCore
public import LowerBatch30

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow30 : intervalExcluded (bridgeP 3179483 148) (bridgeEnd 3179483 148) :=
  interval_power 3179483 148 5 1784 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain30 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3179483 148) :=
  intervalExcluded_join _ (bridgeEnd 4775909 144) _ _ lowerChain29 lowerWindow30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow31 : intervalExcluded (bridgeP 4836173 144) (bridgeEnd 4836173 144) :=
  interval_power 4836173 144 2 2200 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain31 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4836173 144) :=
  intervalExcluded_join _ (bridgeEnd 3179483 148) _ _ lowerChain30 lowerWindow31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow32 : intervalExcluded (bridgeP 3941837 146) (bridgeEnd 3941837 146) :=
  interval_power 3941837 146 2 1986 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain32 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3941837 146) :=
  intervalExcluded_join _ (bridgeEnd 4836173 144) _ _ lowerChain31 lowerWindow32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow33 : intervalExcluded (bridgeP 7568921 140) (bridgeEnd 7568921 140) :=
  interval_power 7568921 140 2 2752 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain33 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 7568921 140) :=
  intervalExcluded_join _ (bridgeEnd 3941837 146) _ _ lowerChain32 lowerWindow33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow34 : intervalExcluded (bridgeP 4921613 144) (bridgeEnd 4921613 144) :=
  interval_power 4921613 144 2 2219 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain34 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4921613 144) :=
  intervalExcluded_join _ (bridgeEnd 7568921 140) _ _ lowerChain33 lowerWindow34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow35 : intervalExcluded (bridgeP 4950521 144) (bridgeEnd 4950521 144) :=
  interval_power 4950521 144 2 2225 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain35 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4950521 144) :=
  intervalExcluded_join _ (bridgeEnd 4921613 144) _ _ lowerChain34 lowerWindow35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow36 : intervalExcluded (bridgeP 4034999 146) (bridgeEnd 4034999 146) :=
  interval_power 4034999 146 11 2009 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain36 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4034999 146) :=
  intervalExcluded_join _ (bridgeEnd 4950521 144) _ _ lowerChain35 lowerWindow36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow37 : intervalExcluded (bridgeP 3308939 148) (bridgeEnd 3308939 148) :=
  interval_power 3308939 148 29 1820 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain37 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3308939 148) :=
  intervalExcluded_join _ (bridgeEnd 4034999 146) _ _ lowerChain36 lowerWindow37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow38 : intervalExcluded (bridgeP 2729459 150) (bridgeEnd 2729459 150) :=
  interval_power 2729459 150 7 1653 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain38 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2729459 150) :=
  intervalExcluded_join _ (bridgeEnd 3308939 148) _ _ lowerChain37 lowerWindow38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow39 : intervalExcluded (bridgeP 4104251 146) (bridgeEnd 4104251 146) :=
  interval_power 4104251 146 5 2026 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain39 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4104251 146) :=
  intervalExcluded_join _ (bridgeEnd 2729459 150) _ _ lowerChain38 lowerWindow39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow40 : intervalExcluded (bridgeP 2757917 150) (bridgeEnd 2757917 150) :=
  interval_power 2757917 150 2 1661 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain40 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2757917 150) :=
  intervalExcluded_join _ (bridgeEnd 4104251 146) _ _ lowerChain39 lowerWindow40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow41 : intervalExcluded (bridgeP 2281001 152) (bridgeEnd 2281001 152) :=
  interval_power 2281001 152 2 1511 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain41 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2281001 152) :=
  intervalExcluded_join _ (bridgeEnd 2757917 150) _ _ lowerChain40 lowerWindow41 (by decide +kernel)

#print axioms lowerChain41
end Erdos287
