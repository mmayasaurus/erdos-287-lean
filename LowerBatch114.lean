module

public import BridgeCore
public import LowerBatch102

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow102 : intervalExcluded (bridgeP 3150311 152) (bridgeEnd 3150311 152) :=
  interval_power 3150311 152 5 1775 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain102 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3150311 152) :=
  intervalExcluded_join _ (bridgeEnd 11177759 140) _ _ lowerChain101 lowerWindow102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow103 : intervalExcluded (bridgeP 2603441 154) (bridgeEnd 2603441 154) :=
  interval_power 2603441 154 2 1614 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain103 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2603441 154) :=
  intervalExcluded_join _ (bridgeEnd 3150311 152) _ _ lowerChain102 lowerWindow103 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow104 : intervalExcluded (bridgeP 3174953 152) (bridgeEnd 3174953 152) :=
  interval_power 3174953 152 2 1782 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain104 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3174953 152) :=
  intervalExcluded_join _ (bridgeEnd 2603441 154) _ _ lowerChain103 lowerWindow104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow105 : intervalExcluded (bridgeP 3891389 150) (bridgeEnd 3891389 150) :=
  interval_power 3891389 150 2 1973 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain105 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3891389 150) :=
  intervalExcluded_join _ (bridgeEnd 3174953 152) _ _ lowerChain104 lowerWindow105 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow106 : intervalExcluded (bridgeP 2645267 154) (bridgeEnd 2645267 154) :=
  interval_power 2645267 154 5 1627 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain106 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2645267 154) :=
  intervalExcluded_join _ (bridgeEnd 3891389 150) _ _ lowerChain105 lowerWindow106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow107 : intervalExcluded (bridgeP 3938141 150) (bridgeEnd 3938141 150) :=
  interval_power 3938141 150 2 1985 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain107 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3938141 150) :=
  intervalExcluded_join _ (bridgeEnd 2645267 154) _ _ lowerChain106 lowerWindow107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow108 : intervalExcluded (bridgeP 3954371 150) (bridgeEnd 3954371 150) :=
  interval_power 3954371 150 5 1989 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain108 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3954371 150) :=
  intervalExcluded_join _ (bridgeEnd 3938141 150) _ _ lowerChain107 lowerWindow108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow109 : intervalExcluded (bridgeP 4881053 148) (bridgeEnd 4881053 148) :=
  interval_power 4881053 148 2 2210 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain109 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4881053 148) :=
  intervalExcluded_join _ (bridgeEnd 3954371 150) _ _ lowerChain108 lowerWindow109 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow110 : intervalExcluded (bridgeP 4903403 148) (bridgeEnd 4903403 148) :=
  interval_power 4903403 148 5 2215 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain110 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4903403 148) :=
  intervalExcluded_join _ (bridgeEnd 4881053 148) _ _ lowerChain109 lowerWindow110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow111 : intervalExcluded (bridgeP 4929203 148) (bridgeEnd 4929203 148) :=
  interval_power 4929203 148 5 2221 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain111 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4929203 148) :=
  intervalExcluded_join _ (bridgeEnd 4903403 148) _ _ lowerChain110 lowerWindow111 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow112 : intervalExcluded (bridgeP 4038857 150) (bridgeEnd 4038857 150) :=
  interval_power 4038857 150 2 2010 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain112 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4038857 150) :=
  intervalExcluded_join _ (bridgeEnd 4929203 148) _ _ lowerChain111 lowerWindow112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow113 : intervalExcluded (bridgeP 2739437 154) (bridgeEnd 2739437 154) :=
  interval_power 2739437 154 2 1656 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain113 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2739437 154) :=
  intervalExcluded_join _ (bridgeEnd 4038857 150) _ _ lowerChain112 lowerWindow113 (by decide +kernel)

#print axioms lowerChain113
end Erdos287
