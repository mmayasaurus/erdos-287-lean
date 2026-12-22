module

public import BridgeCore
public import PrefixBatch180

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow180 : intervalExcluded (bridgeP 2554397 146) (bridgeEnd 2554397 146) :=
  interval_power 2554397 146 2 1599 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain180 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2554397 146) :=
  intervalExcluded_join _ (bridgeEnd 2539961 146) _ _ prefixChain179 prefixWindow180 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow181 : intervalExcluded (bridgeP 3141689 144) (bridgeEnd 3141689 144) :=
  interval_power 3141689 144 2 1773 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain181 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3141689 144) :=
  intervalExcluded_join _ (bridgeEnd 2554397 146) _ _ prefixChain180 prefixWindow181 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow182 : intervalExcluded (bridgeP 4834451 140) (bridgeEnd 4834451 140) :=
  interval_power 4834451 140 5 2199 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain182 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4834451 140) :=
  intervalExcluded_join _ (bridgeEnd 3141689 144) _ _ prefixChain181 prefixWindow182 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow183 : intervalExcluded (bridgeP 4861673 140) (bridgeEnd 4861673 140) :=
  interval_power 4861673 140 2 2205 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain183 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4861673 140) :=
  intervalExcluded_join _ (bridgeEnd 4834451 140) _ _ prefixChain182 prefixWindow183 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow184 : intervalExcluded (bridgeP 2607929 146) (bridgeEnd 2607929 146) :=
  interval_power 2607929 146 2 1615 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain184 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2607929 146) :=
  intervalExcluded_join _ (bridgeEnd 4861673 140) _ _ prefixChain183 prefixWindow184 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow185 : intervalExcluded (bridgeP 4920911 140) (bridgeEnd 4920911 140) :=
  interval_power 4920911 140 5 2219 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain185 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4920911 140) :=
  intervalExcluded_join _ (bridgeEnd 2607929 146) _ _ prefixChain184 prefixWindow185 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow186 : intervalExcluded (bridgeP 4946723 140) (bridgeEnd 4946723 140) :=
  interval_power 4946723 140 5 2225 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain186 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4946723 140) :=
  intervalExcluded_join _ (bridgeEnd 4920911 140) _ _ prefixChain185 prefixWindow186 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow187 : intervalExcluded (bridgeP 3255299 144) (bridgeEnd 3255299 144) :=
  interval_power 3255299 144 7 1805 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain187 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3255299 144) :=
  intervalExcluded_join _ (bridgeEnd 4946723 140) _ _ prefixChain186 prefixWindow187 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow188 : intervalExcluded (bridgeP 3262673 144) (bridgeEnd 3262673 144) :=
  interval_power 3262673 144 2 1807 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain188 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3262673 144) :=
  intervalExcluded_join _ (bridgeEnd 3255299 144) _ _ prefixChain187 prefixWindow188 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow189 : intervalExcluded (bridgeP 4049471 142) (bridgeEnd 4049471 142) :=
  interval_power 4049471 142 5 2013 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain189 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4049471 142) :=
  intervalExcluded_join _ (bridgeEnd 3262673 144) _ _ prefixChain188 prefixWindow189 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow190 : intervalExcluded (bridgeP 2207099 148) (bridgeEnd 2207099 148) :=
  interval_power 2207099 148 13 1486 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain190 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2207099 148) :=
  intervalExcluded_join _ (bridgeEnd 4049471 142) _ _ prefixChain189 prefixWindow190 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow191 : intervalExcluded (bridgeP 4093541 142) (bridgeEnd 4093541 142) :=
  interval_power 4093541 142 2 2024 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain191 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4093541 142) :=
  intervalExcluded_join _ (bridgeEnd 2207099 148) _ _ prefixChain190 prefixWindow191 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow192 : intervalExcluded (bridgeP 2722469 146) (bridgeEnd 2722469 146) :=
  interval_power 2722469 146 2 1650 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain192 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2722469 146) :=
  intervalExcluded_join _ (bridgeEnd 4093541 142) _ _ prefixChain191 prefixWindow192 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow193 : intervalExcluded (bridgeP 2245391 148) (bridgeEnd 2245391 148) :=
  interval_power 2245391 148 5 1499 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain193 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2245391 148) :=
  intervalExcluded_join _ (bridgeEnd 2722469 146) _ _ prefixChain192 prefixWindow193 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow194 : intervalExcluded (bridgeP 3382349 144) (bridgeEnd 3382349 144) :=
  interval_power 3382349 144 2 1840 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain194 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3382349 144) :=
  intervalExcluded_join _ (bridgeEnd 2245391 148) _ _ prefixChain193 prefixWindow194 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow195 : intervalExcluded (bridgeP 3402383 144) (bridgeEnd 3402383 144) :=
  interval_power 3402383 144 5 1845 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain195 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3402383 144) :=
  intervalExcluded_join _ (bridgeEnd 3382349 144) _ _ prefixChain194 prefixWindow195 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow196 : intervalExcluded (bridgeP 2790971 146) (bridgeEnd 2790971 146) :=
  interval_power 2790971 146 5 1671 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain196 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2790971 146) :=
  intervalExcluded_join _ (bridgeEnd 3402383 144) _ _ prefixChain195 prefixWindow196 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow197 : intervalExcluded (bridgeP 4256429 142) (bridgeEnd 4256429 142) :=
  interval_power 4256429 142 2 2064 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain197 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4256429 142) :=
  intervalExcluded_join _ (bridgeEnd 2790971 146) _ _ prefixChain196 prefixWindow197 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow198 : intervalExcluded (bridgeP 4260041 142) (bridgeEnd 4260041 142) :=
  interval_power 4260041 142 2 2064 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain198 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4260041 142) :=
  intervalExcluded_join _ (bridgeEnd 4256429 142) _ _ prefixChain197 prefixWindow198 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow199 : intervalExcluded (bridgeP 10594079 134) (bridgeEnd 10594079 134) :=
  interval_power 10594079 134 11 3255 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain199 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 10594079 134) :=
  intervalExcluded_join _ (bridgeEnd 4260041 142) _ _ prefixChain198 prefixWindow199 (by decide +kernel)

#print axioms prefixChain199
end Erdos287
