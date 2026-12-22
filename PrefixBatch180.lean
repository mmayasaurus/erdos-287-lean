module

public import BridgeCore
public import PrefixBatch160

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow160 : intervalExcluded (bridgeP 4263953 140) (bridgeEnd 4263953 140) :=
  interval_power 4263953 140 2 2065 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain160 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4263953 140) :=
  intervalExcluded_join _ (bridgeEnd 2271881 146) _ _ prefixChain159 prefixWindow160 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow161 : intervalExcluded (bridgeP 2817173 144) (bridgeEnd 2817173 144) :=
  interval_power 2817173 144 2 1679 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain161 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2817173 144) :=
  intervalExcluded_join _ (bridgeEnd 4263953 140) _ _ prefixChain160 prefixWindow161 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow162 : intervalExcluded (bridgeP 4322453 140) (bridgeEnd 4322453 140) :=
  interval_power 4322453 140 2 2080 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain162 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4322453 140) :=
  intervalExcluded_join _ (bridgeEnd 2817173 144) _ _ prefixChain161 prefixWindow162 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow163 : intervalExcluded (bridgeP 2850383 144) (bridgeEnd 2850383 144) :=
  interval_power 2850383 144 5 1689 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain163 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2850383 144) :=
  intervalExcluded_join _ (bridgeEnd 4322453 140) _ _ prefixChain162 prefixWindow163 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow164 : intervalExcluded (bridgeP 2869901 144) (bridgeEnd 2869901 144) :=
  interval_power 2869901 144 2 1695 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain164 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2869901 144) :=
  intervalExcluded_join _ (bridgeEnd 2850383 144) _ _ prefixChain163 prefixWindow164 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow165 : intervalExcluded (bridgeP 4403753 140) (bridgeEnd 4403753 140) :=
  interval_power 4403753 140 2 2099 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain165 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4403753 140) :=
  intervalExcluded_join _ (bridgeEnd 2869901 144) _ _ prefixChain164 prefixWindow165 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow166 : intervalExcluded (bridgeP 4432541 140) (bridgeEnd 4432541 140) :=
  interval_power 4432541 140 2 2106 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain166 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4432541 140) :=
  intervalExcluded_join _ (bridgeEnd 4403753 140) _ _ prefixChain165 prefixWindow166 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow167 : intervalExcluded (bridgeP 4462121 140) (bridgeEnd 4462121 140) :=
  interval_power 4462121 140 2 2113 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain167 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4462121 140) :=
  intervalExcluded_join _ (bridgeEnd 4432541 140) _ _ prefixChain166 prefixWindow167 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow168 : intervalExcluded (bridgeP 2940053 144) (bridgeEnd 2940053 144) :=
  interval_power 2940053 144 2 1715 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain168 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2940053 144) :=
  intervalExcluded_join _ (bridgeEnd 4462121 140) _ _ prefixChain167 prefixWindow168 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow169 : intervalExcluded (bridgeP 3638777 142) (bridgeEnd 3638777 142) :=
  interval_power 3638777 142 2 1908 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain169 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3638777 142) :=
  intervalExcluded_join _ (bridgeEnd 2940053 144) _ _ prefixChain168 prefixWindow169 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow170 : intervalExcluded (bridgeP 2967323 144) (bridgeEnd 2967323 144) :=
  interval_power 2967323 144 5 1723 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain170 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2967323 144) :=
  intervalExcluded_join _ (bridgeEnd 3638777 142) _ _ prefixChain169 prefixWindow170 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow171 : intervalExcluded (bridgeP 2987429 144) (bridgeEnd 2987429 144) :=
  interval_power 2987429 144 2 1729 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain171 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2987429 144) :=
  intervalExcluded_join _ (bridgeEnd 2967323 144) _ _ prefixChain170 prefixWindow171 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow172 : intervalExcluded (bridgeP 2453597 146) (bridgeEnd 2453597 146) :=
  interval_power 2453597 146 2 1567 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain172 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2453597 146) :=
  intervalExcluded_join _ (bridgeEnd 2987429 144) _ _ prefixChain171 prefixWindow172 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow173 : intervalExcluded (bridgeP 2456639 146) (bridgeEnd 2456639 146) :=
  interval_power 2456639 146 11 1568 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain173 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2456639 146) :=
  intervalExcluded_join _ (bridgeEnd 2453597 146) _ _ prefixChain172 prefixWindow173 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow174 : intervalExcluded (bridgeP 11646191 132) (bridgeEnd 11646191 132) :=
  interval_power 11646191 132 5 3413 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain174 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 11646191 132) :=
  intervalExcluded_join _ (bridgeEnd 2456639 146) _ _ prefixChain173 prefixWindow174 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow175 : intervalExcluded (bridgeP 3754757 142) (bridgeEnd 3754757 142) :=
  interval_power 3754757 142 2 1938 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain175 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3754757 142) :=
  intervalExcluded_join _ (bridgeEnd 11646191 132) _ _ prefixChain174 prefixWindow175 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow176 : intervalExcluded (bridgeP 2503859 146) (bridgeEnd 2503859 146) :=
  interval_power 2503859 146 13 1583 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain176 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2503859 146) :=
  intervalExcluded_join _ (bridgeEnd 3754757 142) _ _ prefixChain175 prefixWindow176 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow177 : intervalExcluded (bridgeP 4708619 140) (bridgeEnd 4708619 140) :=
  interval_power 4708619 140 13 2170 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain177 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4708619 140) :=
  intervalExcluded_join _ (bridgeEnd 2503859 146) _ _ prefixChain176 prefixWindow177 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow178 : intervalExcluded (bridgeP 3102173 144) (bridgeEnd 3102173 144) :=
  interval_power 3102173 144 2 1762 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain178 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3102173 144) :=
  intervalExcluded_join _ (bridgeEnd 4708619 140) _ _ prefixChain177 prefixWindow178 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow179 : intervalExcluded (bridgeP 2539961 146) (bridgeEnd 2539961 146) :=
  interval_power 2539961 146 2 1594 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain179 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2539961 146) :=
  intervalExcluded_join _ (bridgeEnd 3102173 144) _ _ prefixChain178 prefixWindow179 (by decide +kernel)

#print axioms prefixChain179
end Erdos287
