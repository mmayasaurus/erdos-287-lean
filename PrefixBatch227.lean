module

public import BridgeCore
public import PrefixBatch220

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow220 : intervalExcluded (bridgeP 3180707 146) (bridgeEnd 3180707 146) :=
  interval_power 3180707 146 5 1784 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain220 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3180707 146) :=
  intervalExcluded_join _ (bridgeEnd 2591261 148) _ _ prefixChain219 prefixWindow220 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow221 : intervalExcluded (bridgeP 4850621 142) (bridgeEnd 4850621 142) :=
  interval_power 4850621 142 2 2203 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain221 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4850621 142) :=
  intervalExcluded_join _ (bridgeEnd 3180707 146) _ _ prefixChain220 prefixWindow221 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow222 : intervalExcluded (bridgeP 3211451 146) (bridgeEnd 3211451 146) :=
  interval_power 3211451 146 5 1793 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain222 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3211451 146) :=
  intervalExcluded_join _ (bridgeEnd 4850621 142) _ _ prefixChain221 prefixWindow222 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow223 : intervalExcluded (bridgeP 4916027 142) (bridgeEnd 4916027 142) :=
  interval_power 4916027 142 5 2218 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain223 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4916027 142) :=
  intervalExcluded_join _ (bridgeEnd 3211451 146) _ _ prefixChain222 prefixWindow223 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow224 : intervalExcluded (bridgeP 4000679 144) (bridgeEnd 4000679 144) :=
  interval_power 4000679 144 7 2001 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain224 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4000679 144) :=
  intervalExcluded_join _ (bridgeEnd 4916027 142) _ _ prefixChain223 prefixWindow224 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow225 : intervalExcluded (bridgeP 3271487 146) (bridgeEnd 3271487 146) :=
  interval_power 3271487 146 5 1809 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain225 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3271487 146) :=
  intervalExcluded_join _ (bridgeEnd 4000679 144) _ _ prefixChain224 prefixWindow225 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow226 : intervalExcluded (bridgeP 2210591 150) (bridgeEnd 2210591 150) :=
  interval_power 2210591 150 5 1487 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain226 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2210591 150) :=
  intervalExcluded_join _ (bridgeEnd 3271487 146) _ _ prefixChain225 prefixWindow226 (by decide +kernel)

#print axioms prefixChain226
end Erdos287
