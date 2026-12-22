module

public import BridgeCore
public import PrefixBatch200

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow200 : intervalExcluded (bridgeP 2846957 146) (bridgeEnd 2846957 146) :=
  interval_power 2846957 146 2 1688 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain200 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2846957 146) :=
  intervalExcluded_join _ (bridgeEnd 10594079 134) _ _ prefixChain199 prefixWindow200 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow201 : intervalExcluded (bridgeP 4336019 142) (bridgeEnd 4336019 142) :=
  interval_power 4336019 142 7 2083 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain201 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4336019 142) :=
  intervalExcluded_join _ (bridgeEnd 2846957 146) _ _ prefixChain200 prefixWindow201 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow202 : intervalExcluded (bridgeP 4359827 142) (bridgeEnd 4359827 142) :=
  interval_power 4359827 142 5 2089 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain202 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4359827 142) :=
  intervalExcluded_join _ (bridgeEnd 4336019 142) _ _ prefixChain201 prefixWindow202 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow203 : intervalExcluded (bridgeP 4389731 142) (bridgeEnd 4389731 142) :=
  interval_power 4389731 142 5 2096 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain203 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4389731 142) :=
  intervalExcluded_join _ (bridgeEnd 4359827 142) _ _ prefixChain202 prefixWindow203 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow204 : intervalExcluded (bridgeP 3576479 144) (bridgeEnd 3576479 144) :=
  interval_power 3576479 144 7 1892 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain204 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3576479 144) :=
  intervalExcluded_join _ (bridgeEnd 4389731 142) _ _ prefixChain203 prefixWindow204 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow205 : intervalExcluded (bridgeP 4442159 142) (bridgeEnd 4442159 142) :=
  interval_power 4442159 142 11 2108 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain205 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4442159 142) :=
  intervalExcluded_join _ (bridgeEnd 3576479 144) _ _ prefixChain204 prefixWindow205 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow206 : intervalExcluded (bridgeP 4467809 142) (bridgeEnd 4467809 142) :=
  interval_power 4467809 142 2 2114 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain206 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4467809 142) :=
  intervalExcluded_join _ (bridgeEnd 4442159 142) _ _ prefixChain205 prefixWindow206 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow207 : intervalExcluded (bridgeP 2964041 146) (bridgeEnd 2964041 146) :=
  interval_power 2964041 146 2 1722 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain207 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2964041 146) :=
  intervalExcluded_join _ (bridgeEnd 4467809 142) _ _ prefixChain206 prefixWindow207 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow208 : intervalExcluded (bridgeP 2982569 146) (bridgeEnd 2982569 146) :=
  interval_power 2982569 146 2 1728 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain208 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2982569 146) :=
  intervalExcluded_join _ (bridgeEnd 2964041 146) _ _ prefixChain207 prefixWindow208 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow209 : intervalExcluded (bridgeP 3683909 144) (bridgeEnd 3683909 144) :=
  interval_power 3683909 144 2 1920 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain209 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3683909 144) :=
  intervalExcluded_join _ (bridgeEnd 2982569 146) _ _ prefixChain208 prefixWindow209 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow210 : intervalExcluded (bridgeP 4577957 142) (bridgeEnd 4577957 142) :=
  interval_power 4577957 142 2 2140 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain210 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4577957 142) :=
  intervalExcluded_join _ (bridgeEnd 3683909 144) _ _ prefixChain209 prefixWindow210 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow211 : intervalExcluded (bridgeP 3031577 146) (bridgeEnd 3031577 146) :=
  interval_power 3031577 146 2 1742 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain211 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3031577 146) :=
  intervalExcluded_join _ (bridgeEnd 4577957 142) _ _ prefixChain210 prefixWindow211 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow212 : intervalExcluded (bridgeP 4630139 142) (bridgeEnd 4630139 142) :=
  interval_power 4630139 142 7 2152 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain212 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4630139 142) :=
  intervalExcluded_join _ (bridgeEnd 3031577 146) _ _ prefixChain211 prefixWindow212 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow213 : intervalExcluded (bridgeP 3064121 146) (bridgeEnd 3064121 146) :=
  interval_power 3064121 146 2 1751 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain213 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3064121 146) :=
  intervalExcluded_join _ (bridgeEnd 4630139 142) _ _ prefixChain212 prefixWindow213 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow214 : intervalExcluded (bridgeP 9179249 136) (bridgeEnd 9179249 136) :=
  interval_power 9179249 136 2 3030 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain214 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 9179249 136) :=
  intervalExcluded_join _ (bridgeEnd 3064121 146) _ _ prefixChain213 prefixWindow214 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow215 : intervalExcluded (bridgeP 3805001 144) (bridgeEnd 3805001 144) :=
  interval_power 3805001 144 2 1951 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain215 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3805001 144) :=
  intervalExcluded_join _ (bridgeEnd 9179249 136) _ _ prefixChain214 prefixWindow215 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow216 : intervalExcluded (bridgeP 11769431 134) (bridgeEnd 11769431 134) :=
  interval_power 11769431 134 5 3431 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain216 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 11769431 134) :=
  intervalExcluded_join _ (bridgeEnd 3805001 144) _ _ prefixChain215 prefixWindow216 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow217 : intervalExcluded (bridgeP 3134771 146) (bridgeEnd 3134771 146) :=
  interval_power 3134771 146 5 1771 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain217 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3134771 146) :=
  intervalExcluded_join _ (bridgeEnd 11769431 134) _ _ prefixChain216 prefixWindow217 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow218 : intervalExcluded (bridgeP 3871961 144) (bridgeEnd 3871961 144) :=
  interval_power 3871961 144 2 1968 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain218 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3871961 144) :=
  intervalExcluded_join _ (bridgeEnd 3134771 146) _ _ prefixChain217 prefixWindow218 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow219 : intervalExcluded (bridgeP 2591261 148) (bridgeEnd 2591261 148) :=
  interval_power 2591261 148 2 1610 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain219 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2591261 148) :=
  intervalExcluded_join _ (bridgeEnd 3871961 144) _ _ prefixChain218 prefixWindow219 (by decide +kernel)

#print axioms prefixChain219
end Erdos287
