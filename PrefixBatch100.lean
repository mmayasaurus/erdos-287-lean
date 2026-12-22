module

public import BridgeCore
public import PrefixBatch80

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow80 : intervalExcluded (bridgeP 2766713 140) (bridgeEnd 2766713 140) :=
  interval_power 2766713 140 2 1664 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain80 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2766713 140) :=
  intervalExcluded_join _ (bridgeEnd 2234207 142) _ _ prefixChain79 prefixWindow80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow81 : intervalExcluded (bridgeP 4291979 136) (bridgeEnd 4291979 136) :=
  interval_power 4291979 136 13 2072 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain81 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4291979 136) :=
  intervalExcluded_join _ (bridgeEnd 2766713 140) _ _ prefixChain80 prefixWindow81 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow82 : intervalExcluded (bridgeP 2276411 142) (bridgeEnd 2276411 142) :=
  interval_power 2276411 142 5 1509 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain82 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2276411 142) :=
  intervalExcluded_join _ (bridgeEnd 4291979 136) _ _ prefixChain81 prefixWindow82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow83 : intervalExcluded (bridgeP 4351409 136) (bridgeEnd 4351409 136) :=
  interval_power 4351409 136 2 2087 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain83 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4351409 136) :=
  intervalExcluded_join _ (bridgeEnd 2276411 142) _ _ prefixChain82 prefixWindow83 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow84 : intervalExcluded (bridgeP 2305169 142) (bridgeEnd 2305169 142) :=
  interval_power 2305169 142 2 1519 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain84 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2305169 142) :=
  intervalExcluded_join _ (bridgeEnd 4351409 136) _ _ prefixChain83 prefixWindow84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow85 : intervalExcluded (bridgeP 3535319 138) (bridgeEnd 3535319 138) :=
  interval_power 3535319 138 7 1881 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain85 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3535319 138) :=
  intervalExcluded_join _ (bridgeEnd 2305169 142) _ _ prefixChain84 prefixWindow85 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow86 : intervalExcluded (bridgeP 2871749 140) (bridgeEnd 2871749 140) :=
  interval_power 2871749 140 2 1695 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain86 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2871749 140) :=
  intervalExcluded_join _ (bridgeEnd 3535319 138) _ _ prefixChain85 prefixWindow86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow87 : intervalExcluded (bridgeP 4463663 136) (bridgeEnd 4463663 136) :=
  interval_power 4463663 136 5 2113 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain87 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4463663 136) :=
  intervalExcluded_join _ (bridgeEnd 2871749 140) _ _ prefixChain86 prefixWindow87 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow88 : intervalExcluded (bridgeP 2910101 140) (bridgeEnd 2910101 140) :=
  interval_power 2910101 140 2 1706 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain88 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2910101 140) :=
  intervalExcluded_join _ (bridgeEnd 4463663 136) _ _ prefixChain87 prefixWindow88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow89 : intervalExcluded (bridgeP 3618827 138) (bridgeEnd 3618827 138) :=
  interval_power 3618827 138 5 1903 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain89 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3618827 138) :=
  intervalExcluded_join _ (bridgeEnd 2910101 140) _ _ prefixChain88 prefixWindow89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow90 : intervalExcluded (bridgeP 4540493 136) (bridgeEnd 4540493 136) :=
  interval_power 4540493 136 2 2131 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain90 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4540493 136) :=
  intervalExcluded_join _ (bridgeEnd 3618827 138) _ _ prefixChain89 prefixWindow90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow91 : intervalExcluded (bridgeP 4565903 136) (bridgeEnd 4565903 136) :=
  interval_power 4565903 136 5 2137 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain91 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4565903 136) :=
  intervalExcluded_join _ (bridgeEnd 4540493 136) _ _ prefixChain90 prefixWindow91 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow92 : intervalExcluded (bridgeP 2975183 140) (bridgeEnd 2975183 140) :=
  interval_power 2975183 140 5 1725 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain92 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2975183 140) :=
  intervalExcluded_join _ (bridgeEnd 4565903 136) _ _ prefixChain91 prefixWindow92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow93 : intervalExcluded (bridgeP 4630013 136) (bridgeEnd 4630013 136) :=
  interval_power 4630013 136 2 2152 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain93 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4630013 136) :=
  intervalExcluded_join _ (bridgeEnd 2975183 140) _ _ prefixChain92 prefixWindow93 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow94 : intervalExcluded (bridgeP 4639823 136) (bridgeEnd 4639823 136) :=
  interval_power 4639823 136 5 2155 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain94 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4639823 136) :=
  intervalExcluded_join _ (bridgeEnd 4630013 136) _ _ prefixChain93 prefixWindow94 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow95 : intervalExcluded (bridgeP 4672769 136) (bridgeEnd 4672769 136) :=
  interval_power 4672769 136 2 2162 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain95 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4672769 136) :=
  intervalExcluded_join _ (bridgeEnd 4639823 136) _ _ prefixChain94 prefixWindow95 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow96 : intervalExcluded (bridgeP 3768899 138) (bridgeEnd 3768899 138) :=
  interval_power 3768899 138 19 1942 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain96 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3768899 138) :=
  intervalExcluded_join _ (bridgeEnd 4672769 136) _ _ prefixChain95 prefixWindow96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow97 : intervalExcluded (bridgeP 12280841 128) (bridgeEnd 12280841 128) :=
  interval_power 12280841 128 2 3505 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain97 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 12280841 128) :=
  intervalExcluded_join _ (bridgeEnd 3768899 138) _ _ prefixChain96 prefixWindow97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow98 : intervalExcluded (bridgeP 3069083 140) (bridgeEnd 3069083 140) :=
  interval_power 3069083 140 5 1752 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain98 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3069083 140) :=
  intervalExcluded_join _ (bridgeEnd 12280841 128) _ _ prefixChain97 prefixWindow98 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow99 : intervalExcluded (bridgeP 3824669 138) (bridgeEnd 3824669 138) :=
  interval_power 3824669 138 2 1956 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain99 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3824669 138) :=
  intervalExcluded_join _ (bridgeEnd 3069083 140) _ _ prefixChain98 prefixWindow99 (by decide +kernel)

#print axioms prefixChain99
end Erdos287
