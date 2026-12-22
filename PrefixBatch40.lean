module

public import BridgeCore
public import PrefixBatch20

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow20 : intervalExcluded (bridgeP 3709157 134) (bridgeEnd 3709157 134) :=
  interval_power 3709157 134 2 1926 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain20 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3709157 134) :=
  intervalExcluded_join _ (bridgeEnd 3682961 134) _ _ prefixChain19 prefixWindow20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow21 : intervalExcluded (bridgeP 2416751 138) (bridgeEnd 2416751 138) :=
  interval_power 2416751 138 5 1555 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain21 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2416751 138) :=
  intervalExcluded_join _ (bridgeEnd 3709157 134) _ _ prefixChain20 prefixWindow21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow22 : intervalExcluded (bridgeP 3013151 136) (bridgeEnd 3013151 136) :=
  interval_power 3013151 136 5 1736 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain22 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3013151 136) :=
  intervalExcluded_join _ (bridgeEnd 2416751 138) _ _ prefixChain21 prefixWindow22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow23 : intervalExcluded (bridgeP 4744793 132) (bridgeEnd 4744793 132) :=
  interval_power 4744793 132 2 2179 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain23 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4744793 132) :=
  intervalExcluded_join _ (bridgeEnd 3013151 136) _ _ prefixChain22 prefixWindow23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow24 : intervalExcluded (bridgeP 3804329 134) (bridgeEnd 3804329 134) :=
  interval_power 3804329 134 2 1951 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain24 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3804329 134) :=
  intervalExcluded_join _ (bridgeEnd 4744793 132) _ _ prefixChain23 prefixWindow24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow25 : intervalExcluded (bridgeP 4807343 132) (bridgeEnd 4807343 132) :=
  interval_power 4807343 132 5 2193 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain25 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4807343 132) :=
  intervalExcluded_join _ (bridgeEnd 3804329 134) _ _ prefixChain24 prefixWindow25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow26 : intervalExcluded (bridgeP 2485277 138) (bridgeEnd 2485277 138) :=
  interval_power 2485277 138 2 1577 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain26 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2485277 138) :=
  intervalExcluded_join _ (bridgeEnd 4807343 132) _ _ prefixChain25 prefixWindow26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow27 : intervalExcluded (bridgeP 4864901 132) (bridgeEnd 4864901 132) :=
  interval_power 4864901 132 2 2206 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain27 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4864901 132) :=
  intervalExcluded_join _ (bridgeEnd 2485277 138) _ _ prefixChain26 prefixWindow27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow28 : intervalExcluded (bridgeP 3892979 134) (bridgeEnd 3892979 134) :=
  interval_power 3892979 134 29 1974 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain28 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3892979 134) :=
  intervalExcluded_join _ (bridgeEnd 4864901 132) _ _ prefixChain27 prefixWindow28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow29 : intervalExcluded (bridgeP 4922201 132) (bridgeEnd 4922201 132) :=
  interval_power 4922201 132 2 2219 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain29 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4922201 132) :=
  intervalExcluded_join _ (bridgeEnd 3892979 134) _ _ prefixChain28 prefixWindow29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow30 : intervalExcluded (bridgeP 3937469 134) (bridgeEnd 3937469 134) :=
  interval_power 3937469 134 2 1985 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain30 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3937469 134) :=
  intervalExcluded_join _ (bridgeEnd 4922201 132) _ _ prefixChain29 prefixWindow30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow31 : intervalExcluded (bridgeP 3961121 134) (bridgeEnd 3961121 134) :=
  interval_power 3961121 134 2 1991 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain31 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3961121 134) :=
  intervalExcluded_join _ (bridgeEnd 3937469 134) _ _ prefixChain30 prefixWindow31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow32 : intervalExcluded (bridgeP 5012411 132) (bridgeEnd 5012411 132) :=
  interval_power 5012411 132 5 2239 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain32 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 5012411 132) :=
  intervalExcluded_join _ (bridgeEnd 3961121 134) _ _ prefixChain31 prefixWindow32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow33 : intervalExcluded (bridgeP 4010081 134) (bridgeEnd 4010081 134) :=
  interval_power 4010081 134 2 2003 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain33 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4010081 134) :=
  intervalExcluded_join _ (bridgeEnd 5012411 132) _ _ prefixChain32 prefixWindow33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow34 : intervalExcluded (bridgeP 2605751 138) (bridgeEnd 2605751 138) :=
  interval_power 2605751 138 5 1615 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain34 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2605751 138) :=
  intervalExcluded_join _ (bridgeEnd 4010081 134) _ _ prefixChain33 prefixWindow34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow35 : intervalExcluded (bridgeP 4065947 134) (bridgeEnd 4065947 134) :=
  interval_power 4065947 134 5 2017 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain35 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4065947 134) :=
  intervalExcluded_join _ (bridgeEnd 2605751 138) _ _ prefixChain34 prefixWindow35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow36 : intervalExcluded (bridgeP 4082651 134) (bridgeEnd 4082651 134) :=
  interval_power 4082651 134 5 2021 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain36 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4082651 134) :=
  intervalExcluded_join _ (bridgeEnd 4065947 134) _ _ prefixChain35 prefixWindow36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow37 : intervalExcluded (bridgeP 2148491 140) (bridgeEnd 2148491 140) :=
  interval_power 2148491 140 5 1466 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain37 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2148491 140) :=
  intervalExcluded_join _ (bridgeEnd 4082651 134) _ _ prefixChain36 prefixWindow37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow38 : intervalExcluded (bridgeP 2162813 140) (bridgeEnd 2162813 140) :=
  interval_power 2162813 140 2 1471 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain38 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2162813 140) :=
  intervalExcluded_join _ (bridgeEnd 2148491 140) _ _ prefixChain37 prefixWindow38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow39 : intervalExcluded (bridgeP 3328433 136) (bridgeEnd 3328433 136) :=
  interval_power 3328433 136 2 1825 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain39 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3328433 136) :=
  intervalExcluded_join _ (bridgeEnd 2162813 140) _ _ prefixChain38 prefixWindow39 (by decide +kernel)

#print axioms prefixChain39
end Erdos287
