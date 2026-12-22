module

public import BridgeCore
public import PrefixBatch140

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow140 : intervalExcluded (bridgeP 3827651 140) (bridgeEnd 3827651 140) :=
  interval_power 3827651 140 5 1957 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain140 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3827651 140) :=
  intervalExcluded_join _ (bridgeEnd 4733591 138) _ _ prefixChain139 prefixWindow140 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow141 : intervalExcluded (bridgeP 4793429 138) (bridgeEnd 4793429 138) :=
  interval_power 4793429 138 2 2190 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain141 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4793429 138) :=
  intervalExcluded_join _ (bridgeEnd 3827651 140) _ _ prefixChain140 prefixWindow141 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow142 : intervalExcluded (bridgeP 3867923 140) (bridgeEnd 3867923 140) :=
  interval_power 3867923 140 5 1967 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain142 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3867923 140) :=
  intervalExcluded_join _ (bridgeEnd 4793429 138) _ _ prefixChain141 prefixWindow142 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow143 : intervalExcluded (bridgeP 4833947 138) (bridgeEnd 4833947 138) :=
  interval_power 4833947 138 5 2199 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain143 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4833947 138) :=
  intervalExcluded_join _ (bridgeEnd 3867923 140) _ _ prefixChain142 prefixWindow143 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow144 : intervalExcluded (bridgeP 3912893 140) (bridgeEnd 3912893 140) :=
  interval_power 3912893 140 2 1979 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain144 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3912893 140) :=
  intervalExcluded_join _ (bridgeEnd 4833947 138) _ _ prefixChain143 prefixWindow144 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow145 : intervalExcluded (bridgeP 4902857 138) (bridgeEnd 4902857 138) :=
  interval_power 4902857 138 2 2215 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain145 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4902857 138) :=
  intervalExcluded_join _ (bridgeEnd 3912893 140) _ _ prefixChain144 prefixWindow145 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow146 : intervalExcluded (bridgeP 3955139 140) (bridgeEnd 3955139 140) :=
  interval_power 3955139 140 11 1989 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain146 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3955139 140) :=
  intervalExcluded_join _ (bridgeEnd 4902857 138) _ _ prefixChain145 prefixWindow146 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow147 : intervalExcluded (bridgeP 3216677 142) (bridgeEnd 3216677 142) :=
  interval_power 3216677 142 2 1794 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain147 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3216677 142) :=
  intervalExcluded_join _ (bridgeEnd 3955139 140) _ _ prefixChain146 prefixWindow147 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow148 : intervalExcluded (bridgeP 2630819 144) (bridgeEnd 2630819 144) :=
  interval_power 2630819 144 11 1622 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain148 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2630819 144) :=
  intervalExcluded_join _ (bridgeEnd 3216677 142) _ _ prefixChain147 prefixWindow148 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow149 : intervalExcluded (bridgeP 4996637 138) (bridgeEnd 4996637 138) :=
  interval_power 4996637 138 2 2236 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain149 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4996637 138) :=
  intervalExcluded_join _ (bridgeEnd 2630819 144) _ _ prefixChain148 prefixWindow149 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow150 : intervalExcluded (bridgeP 2650463 144) (bridgeEnd 2650463 144) :=
  interval_power 2650463 144 5 1629 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain150 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2650463 144) :=
  intervalExcluded_join _ (bridgeEnd 4996637 138) _ _ prefixChain149 prefixWindow150 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow151 : intervalExcluded (bridgeP 4060313 140) (bridgeEnd 4060313 140) :=
  interval_power 4060313 140 2 2016 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain151 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4060313 140) :=
  intervalExcluded_join _ (bridgeEnd 2650463 144) _ _ prefixChain150 prefixWindow151 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow152 : intervalExcluded (bridgeP 4076591 140) (bridgeEnd 4076591 140) :=
  interval_power 4076591 140 5 2020 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain152 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4076591 140) :=
  intervalExcluded_join _ (bridgeEnd 4060313 140) _ _ prefixChain151 prefixWindow152 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow153 : intervalExcluded (bridgeP 4100543 140) (bridgeEnd 4100543 140) :=
  interval_power 4100543 140 5 2025 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain153 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4100543 140) :=
  intervalExcluded_join _ (bridgeEnd 4076591 140) _ _ prefixChain152 prefixWindow153 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow154 : intervalExcluded (bridgeP 4129199 140) (bridgeEnd 4129199 140) :=
  interval_power 4129199 140 17 2033 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain154 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4129199 140) :=
  intervalExcluded_join _ (bridgeEnd 4100543 140) _ _ prefixChain153 prefixWindow154 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow155 : intervalExcluded (bridgeP 2728499 144) (bridgeEnd 2728499 144) :=
  interval_power 2728499 144 7 1652 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain155 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2728499 144) :=
  intervalExcluded_join _ (bridgeEnd 4129199 140) _ _ prefixChain154 prefixWindow155 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow156 : intervalExcluded (bridgeP 2736221 144) (bridgeEnd 2736221 144) :=
  interval_power 2736221 144 2 1655 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain156 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2736221 144) :=
  intervalExcluded_join _ (bridgeEnd 2728499 144) _ _ prefixChain155 prefixWindow156 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow157 : intervalExcluded (bridgeP 2752049 144) (bridgeEnd 2752049 144) :=
  interval_power 2752049 144 2 1659 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain157 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2752049 144) :=
  intervalExcluded_join _ (bridgeEnd 2736221 144) _ _ prefixChain156 prefixWindow157 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow158 : intervalExcluded (bridgeP 2763353 144) (bridgeEnd 2763353 144) :=
  interval_power 2763353 144 2 1663 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain158 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2763353 144) :=
  intervalExcluded_join _ (bridgeEnd 2752049 144) _ _ prefixChain157 prefixWindow158 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow159 : intervalExcluded (bridgeP 2271881 146) (bridgeEnd 2271881 146) :=
  interval_power 2271881 146 2 1508 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain159 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2271881 146) :=
  intervalExcluded_join _ (bridgeEnd 2763353 144) _ _ prefixChain158 prefixWindow159 (by decide +kernel)

#print axioms prefixChain159
end Erdos287
