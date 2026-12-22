module

public import BridgeCore
public import PrefixBatch120

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow120 : intervalExcluded (bridgeP 2274341 144) (bridgeEnd 2274341 144) :=
  interval_power 2274341 144 2 1509 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain120 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2274341 144) :=
  intervalExcluded_join _ (bridgeEnd 4265969 138) _ _ prefixChain119 prefixWindow120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow121 : intervalExcluded (bridgeP 6773147 134) (bridgeEnd 6773147 134) :=
  interval_power 6773147 134 5 2603 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain121 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 6773147 134) :=
  intervalExcluded_join _ (bridgeEnd 2274341 144) _ _ prefixChain120 prefixWindow121 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow122 : intervalExcluded (bridgeP 4317191 138) (bridgeEnd 4317191 138) :=
  interval_power 4317191 138 5 2078 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain122 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4317191 138) :=
  intervalExcluded_join _ (bridgeEnd 6773147 134) _ _ prefixChain121 prefixWindow122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow123 : intervalExcluded (bridgeP 6836201 134) (bridgeEnd 6836201 134) :=
  interval_power 6836201 134 2 2615 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain123 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 6836201 134) :=
  intervalExcluded_join _ (bridgeEnd 4317191 138) _ _ prefixChain122 prefixWindow123 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow124 : intervalExcluded (bridgeP 2849129 142) (bridgeEnd 2849129 142) :=
  interval_power 2849129 142 2 1688 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain124 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2849129 142) :=
  intervalExcluded_join _ (bridgeEnd 6836201 134) _ _ prefixChain123 prefixWindow124 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow125 : intervalExcluded (bridgeP 2855189 142) (bridgeEnd 2855189 142) :=
  interval_power 2855189 142 2 1690 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain125 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2855189 142) :=
  intervalExcluded_join _ (bridgeEnd 2849129 142) _ _ prefixChain124 prefixWindow125 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow126 : intervalExcluded (bridgeP 2874629 142) (bridgeEnd 2874629 142) :=
  interval_power 2874629 142 2 1696 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain126 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2874629 142) :=
  intervalExcluded_join _ (bridgeEnd 2855189 142) _ _ prefixChain125 prefixWindow126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow127 : intervalExcluded (bridgeP 4426889 138) (bridgeEnd 4426889 138) :=
  interval_power 4426889 138 2 2105 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain127 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4426889 138) :=
  intervalExcluded_join _ (bridgeEnd 2874629 142) _ _ prefixChain126 prefixWindow127 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow128 : intervalExcluded (bridgeP 2365469 144) (bridgeEnd 2365469 144) :=
  interval_power 2365469 144 2 1539 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain128 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2365469 144) :=
  intervalExcluded_join _ (bridgeEnd 4426889 138) _ _ prefixChain127 prefixWindow128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow129 : intervalExcluded (bridgeP 2376371 144) (bridgeEnd 2376371 144) :=
  interval_power 2376371 144 5 1542 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain129 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2376371 144) :=
  intervalExcluded_join _ (bridgeEnd 2365469 144) _ _ prefixChain128 prefixWindow129 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow130 : intervalExcluded (bridgeP 2390051 144) (bridgeEnd 2390051 144) :=
  interval_power 2390051 144 5 1546 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain130 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2390051 144) :=
  intervalExcluded_join _ (bridgeEnd 2376371 144) _ _ prefixChain129 prefixWindow130 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow131 : intervalExcluded (bridgeP 2403659 144) (bridgeEnd 2403659 144) :=
  interval_power 2403659 144 11 1551 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain131 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2403659 144) :=
  intervalExcluded_join _ (bridgeEnd 2390051 144) _ _ prefixChain130 prefixWindow131 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow132 : intervalExcluded (bridgeP 2416013 144) (bridgeEnd 2416013 144) :=
  interval_power 2416013 144 2 1555 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain132 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2416013 144) :=
  intervalExcluded_join _ (bridgeEnd 2403659 144) _ _ prefixChain131 prefixWindow132 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow133 : intervalExcluded (bridgeP 2982377 142) (bridgeEnd 2982377 142) :=
  interval_power 2982377 142 2 1727 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain133 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2982377 142) :=
  intervalExcluded_join _ (bridgeEnd 2416013 144) _ _ prefixChain132 prefixWindow133 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow134 : intervalExcluded (bridgeP 3000377 142) (bridgeEnd 3000377 142) :=
  interval_power 3000377 142 2 1733 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain134 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3000377 142) :=
  intervalExcluded_join _ (bridgeEnd 2982377 142) _ _ prefixChain133 prefixWindow134 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow135 : intervalExcluded (bridgeP 3014147 142) (bridgeEnd 3014147 142) :=
  interval_power 3014147 142 5 1737 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain135 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3014147 142) :=
  intervalExcluded_join _ (bridgeEnd 3000377 142) _ _ prefixChain134 prefixWindow135 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow136 : intervalExcluded (bridgeP 3735773 140) (bridgeEnd 3735773 140) :=
  interval_power 3735773 140 2 1933 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain136 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3735773 140) :=
  intervalExcluded_join _ (bridgeEnd 3014147 142) _ _ prefixChain135 prefixWindow136 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow137 : intervalExcluded (bridgeP 4675241 138) (bridgeEnd 4675241 138) :=
  interval_power 4675241 138 2 2163 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain137 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4675241 138) :=
  intervalExcluded_join _ (bridgeEnd 3735773 140) _ _ prefixChain136 prefixWindow137 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow138 : intervalExcluded (bridgeP 2491091 144) (bridgeEnd 2491091 144) :=
  interval_power 2491091 144 5 1579 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain138 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2491091 144) :=
  intervalExcluded_join _ (bridgeEnd 4675241 138) _ _ prefixChain137 prefixWindow138 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow139 : intervalExcluded (bridgeP 4733591 138) (bridgeEnd 4733591 138) :=
  interval_power 4733591 138 5 2176 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain139 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4733591 138) :=
  intervalExcluded_join _ (bridgeEnd 2491091 144) _ _ prefixChain138 prefixWindow139 (by decide +kernel)

#print axioms prefixChain139
end Erdos287
