module

public import BridgeCore
public import PrefixBatch60

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow60 : intervalExcluded (bridgeP 2470241 140) (bridgeEnd 2470241 140) :=
  interval_power 2470241 140 2 1572 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain60 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2470241 140) :=
  intervalExcluded_join _ (bridgeEnd 3034049 138) _ _ prefixChain59 prefixWindow60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow61 : intervalExcluded (bridgeP 3070817 138) (bridgeEnd 3070817 138) :=
  interval_power 3070817 138 2 1753 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain61 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3070817 138) :=
  intervalExcluded_join _ (bridgeEnd 2470241 140) _ _ prefixChain60 prefixWindow61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow62 : intervalExcluded (bridgeP 2501333 140) (bridgeEnd 2501333 140) :=
  interval_power 2501333 140 2 1582 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain62 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2501333 140) :=
  intervalExcluded_join _ (bridgeEnd 3070817 138) _ _ prefixChain61 prefixWindow62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow63 : intervalExcluded (bridgeP 2511101 140) (bridgeEnd 2511101 140) :=
  interval_power 2511101 140 2 1585 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain63 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2511101 140) :=
  intervalExcluded_join _ (bridgeEnd 2501333 140) _ _ prefixChain62 prefixWindow63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow64 : intervalExcluded (bridgeP 3888923 136) (bridgeEnd 3888923 136) :=
  interval_power 3888923 136 5 1973 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain64 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3888923 136) :=
  intervalExcluded_join _ (bridgeEnd 2511101 140) _ _ prefixChain63 prefixWindow64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow65 : intervalExcluded (bridgeP 4892837 134) (bridgeEnd 4892837 134) :=
  interval_power 4892837 134 2 2212 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain65 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4892837 134) :=
  intervalExcluded_join _ (bridgeEnd 3888923 136) _ _ prefixChain64 prefixWindow65 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow66 : intervalExcluded (bridgeP 3162989 138) (bridgeEnd 3162989 138) :=
  interval_power 3162989 138 2 1779 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain66 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3162989 138) :=
  intervalExcluded_join _ (bridgeEnd 4892837 134) _ _ prefixChain65 prefixWindow66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow67 : intervalExcluded (bridgeP 4956827 134) (bridgeEnd 4956827 134) :=
  interval_power 4956827 134 5 2227 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain67 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4956827 134) :=
  intervalExcluded_join _ (bridgeEnd 3162989 138) _ _ prefixChain66 prefixWindow67 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow68 : intervalExcluded (bridgeP 4986281 134) (bridgeEnd 4986281 134) :=
  interval_power 4986281 134 2 2233 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain68 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4986281 134) :=
  intervalExcluded_join _ (bridgeEnd 4956827 134) _ _ prefixChain67 prefixWindow68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow69 : intervalExcluded (bridgeP 5020307 134) (bridgeEnd 5020307 134) :=
  interval_power 5020307 134 5 2241 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain69 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 5020307 134) :=
  intervalExcluded_join _ (bridgeEnd 4986281 134) _ _ prefixChain68 prefixWindow69 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow70 : intervalExcluded (bridgeP 3240581 138) (bridgeEnd 3240581 138) :=
  interval_power 3240581 138 2 1801 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain70 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3240581 138) :=
  intervalExcluded_join _ (bridgeEnd 5020307 134) _ _ prefixChain69 prefixWindow70 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow71 : intervalExcluded (bridgeP 2633123 140) (bridgeEnd 2633123 140) :=
  interval_power 2633123 140 5 1623 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain71 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2633123 140) :=
  intervalExcluded_join _ (bridgeEnd 3240581 138) _ _ prefixChain70 prefixWindow71 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow72 : intervalExcluded (bridgeP 2639711 140) (bridgeEnd 2639711 140) :=
  interval_power 2639711 140 5 1625 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain72 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2639711 140) :=
  intervalExcluded_join _ (bridgeEnd 2633123 140) _ _ prefixChain71 prefixWindow72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow73 : intervalExcluded (bridgeP 4090649 136) (bridgeEnd 4090649 136) :=
  interval_power 4090649 136 2 2023 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain73 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4090649 136) :=
  intervalExcluded_join _ (bridgeEnd 2639711 140) _ _ prefixChain72 prefixWindow73 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow74 : intervalExcluded (bridgeP 2671649 140) (bridgeEnd 2671649 140) :=
  interval_power 2671649 140 2 1635 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain74 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2671649 140) :=
  intervalExcluded_join _ (bridgeEnd 4090649 136) _ _ prefixChain73 prefixWindow74 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow75 : intervalExcluded (bridgeP 2177627 142) (bridgeEnd 2177627 142) :=
  interval_power 2177627 142 5 1476 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain75 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2177627 142) :=
  intervalExcluded_join _ (bridgeEnd 2671649 140) _ _ prefixChain74 prefixWindow75 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow76 : intervalExcluded (bridgeP 2695871 140) (bridgeEnd 2695871 140) :=
  interval_power 2695871 140 5 1642 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain76 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2695871 140) :=
  intervalExcluded_join _ (bridgeEnd 2177627 142) _ _ prefixChain75 prefixWindow76 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow77 : intervalExcluded (bridgeP 4182593 136) (bridgeEnd 4182593 136) :=
  interval_power 4182593 136 2 2046 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain77 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4182593 136) :=
  intervalExcluded_join _ (bridgeEnd 2695871 140) _ _ prefixChain76 prefixWindow77 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow78 : intervalExcluded (bridgeP 4208123 136) (bridgeEnd 4208123 136) :=
  interval_power 4208123 136 5 2052 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain78 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4208123 136) :=
  intervalExcluded_join _ (bridgeEnd 4182593 136) _ _ prefixChain77 prefixWindow78 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow79 : intervalExcluded (bridgeP 2234207 142) (bridgeEnd 2234207 142) :=
  interval_power 2234207 142 5 1495 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain79 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2234207 142) :=
  intervalExcluded_join _ (bridgeEnd 4208123 136) _ _ prefixChain78 prefixWindow79 (by decide +kernel)

#print axioms prefixChain79
end Erdos287
