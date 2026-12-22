module

public import BridgeCore
public import PrefixBatch40

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow40 : intervalExcluded (bridgeP 2185919 140) (bridgeEnd 2185919 140) :=
  interval_power 2185919 140 29 1479 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain40 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2185919 140) :=
  intervalExcluded_join _ (bridgeEnd 3328433 136) _ _ prefixChain39 prefixWindow40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow41 : intervalExcluded (bridgeP 4212701 134) (bridgeEnd 4212701 134) :=
  interval_power 4212701 134 2 2053 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain41 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4212701 134) :=
  intervalExcluded_join _ (bridgeEnd 2185919 140) _ _ prefixChain40 prefixWindow41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow42 : intervalExcluded (bridgeP 2734307 138) (bridgeEnd 2734307 138) :=
  interval_power 2734307 138 5 1654 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain42 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2734307 138) :=
  intervalExcluded_join _ (bridgeEnd 4212701 134) _ _ prefixChain41 prefixWindow42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow43 : intervalExcluded (bridgeP 4270997 134) (bridgeEnd 4270997 134) :=
  interval_power 4270997 134 2 2067 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain43 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4270997 134) :=
  intervalExcluded_join _ (bridgeEnd 2734307 138) _ _ prefixChain42 prefixWindow43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow44 : intervalExcluded (bridgeP 4298849 134) (bridgeEnd 4298849 134) :=
  interval_power 4298849 134 2 2074 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain44 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4298849 134) :=
  intervalExcluded_join _ (bridgeEnd 4270997 134) _ _ prefixChain43 prefixWindow44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow45 : intervalExcluded (bridgeP 4319351 134) (bridgeEnd 4319351 134) :=
  interval_power 4319351 134 5 2079 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain45 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4319351 134) :=
  intervalExcluded_join _ (bridgeEnd 4298849 134) _ _ prefixChain44 prefixWindow45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow46 : intervalExcluded (bridgeP 2269601 140) (bridgeEnd 2269601 140) :=
  interval_power 2269601 140 2 1507 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain46 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2269601 140) :=
  intervalExcluded_join _ (bridgeEnd 4319351 134) _ _ prefixChain45 prefixWindow46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow47 : intervalExcluded (bridgeP 4381409 134) (bridgeEnd 4381409 134) :=
  interval_power 4381409 134 2 2094 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain47 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4381409 134) :=
  intervalExcluded_join _ (bridgeEnd 2269601 140) _ _ prefixChain46 prefixWindow47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow48 : intervalExcluded (bridgeP 4409459 134) (bridgeEnd 4409459 134) :=
  interval_power 4409459 134 41 2100 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain48 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4409459 134) :=
  intervalExcluded_join _ (bridgeEnd 4381409 134) _ _ prefixChain47 prefixWindow48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow49 : intervalExcluded (bridgeP 3549851 136) (bridgeEnd 3549851 136) :=
  interval_power 3549851 136 5 1885 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain49 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3549851 136) :=
  intervalExcluded_join _ (bridgeEnd 4409459 134) _ _ prefixChain48 prefixWindow49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow50 : intervalExcluded (bridgeP 2876021 138) (bridgeEnd 2876021 138) :=
  interval_power 2876021 138 2 1696 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain50 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2876021 138) :=
  intervalExcluded_join _ (bridgeEnd 3549851 136) _ _ prefixChain49 prefixWindow50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow51 : intervalExcluded (bridgeP 3596189 136) (bridgeEnd 3596189 136) :=
  interval_power 3596189 136 2 1897 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain51 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3596189 136) :=
  intervalExcluded_join _ (bridgeEnd 2876021 138) _ _ prefixChain50 prefixWindow51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow52 : intervalExcluded (bridgeP 2914739 138) (bridgeEnd 2914739 138) :=
  interval_power 2914739 138 11 1708 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain52 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2914739 138) :=
  intervalExcluded_join _ (bridgeEnd 3596189 136) _ _ prefixChain51 prefixWindow52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow53 : intervalExcluded (bridgeP 2373383 140) (bridgeEnd 2373383 140) :=
  interval_power 2373383 140 5 1541 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain53 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2373383 140) :=
  intervalExcluded_join _ (bridgeEnd 2914739 138) _ _ prefixChain52 prefixWindow53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow54 : intervalExcluded (bridgeP 4587761 134) (bridgeEnd 4587761 134) :=
  interval_power 4587761 134 2 2142 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain54 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4587761 134) :=
  intervalExcluded_join _ (bridgeEnd 2373383 140) _ _ prefixChain53 prefixWindow54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow55 : intervalExcluded (bridgeP 3693953 136) (bridgeEnd 3693953 136) :=
  interval_power 3693953 136 2 1922 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain55 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3693953 136) :=
  intervalExcluded_join _ (bridgeEnd 4587761 134) _ _ prefixChain54 prefixWindow55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow56 : intervalExcluded (bridgeP 3714131 136) (bridgeEnd 3714131 136) :=
  interval_power 3714131 136 5 1928 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain56 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3714131 136) :=
  intervalExcluded_join _ (bridgeEnd 3693953 136) _ _ prefixChain55 prefixWindow56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow57 : intervalExcluded (bridgeP 4675247 134) (bridgeEnd 4675247 134) :=
  interval_power 4675247 134 5 2163 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain57 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4675247 134) :=
  intervalExcluded_join _ (bridgeEnd 3714131 136) _ _ prefixChain56 prefixWindow57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow58 : intervalExcluded (bridgeP 3754811 136) (bridgeEnd 3754811 136) :=
  interval_power 3754811 136 5 1938 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain58 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3754811 136) :=
  intervalExcluded_join _ (bridgeEnd 4675247 134) _ _ prefixChain57 prefixWindow58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow59 : intervalExcluded (bridgeP 3034049 138) (bridgeEnd 3034049 138) :=
  interval_power 3034049 138 2 1742 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain59 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3034049 138) :=
  intervalExcluded_join _ (bridgeEnd 3754811 136) _ _ prefixChain58 prefixWindow59 (by decide +kernel)

#print axioms prefixChain59
end Erdos287
