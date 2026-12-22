module

public import BridgeCore

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow0 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 24875141 118) :=
  interval_power 24875141 118 2 4988 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain0 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 24875141 118) :=
  prefixWindow0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow1 : intervalExcluded (bridgeP 2667263 136) (bridgeEnd 2667263 136) :=
  interval_power 2667263 136 5 1634 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain1 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2667263 136) :=
  intervalExcluded_join _ (bridgeEnd 24875141 118) _ _ prefixChain0 prefixWindow1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow2 : intervalExcluded (bridgeP 3333977 134) (bridgeEnd 3333977 134) :=
  interval_power 3333977 134 2 1826 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain2 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3333977 134) :=
  intervalExcluded_join _ (bridgeEnd 2667263 136) _ _ prefixChain1 prefixWindow2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow3 : intervalExcluded (bridgeP 2694911 136) (bridgeEnd 2694911 136) :=
  interval_power 2694911 136 5 1642 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain3 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2694911 136) :=
  intervalExcluded_join _ (bridgeEnd 3333977 134) _ _ prefixChain2 prefixWindow3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow4 : intervalExcluded (bridgeP 4217729 132) (bridgeEnd 4217729 132) :=
  interval_power 4217729 132 2 2054 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain4 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4217729 132) :=
  intervalExcluded_join _ (bridgeEnd 2694911 136) _ _ prefixChain3 prefixWindow4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow5 : intervalExcluded (bridgeP 3387581 134) (bridgeEnd 3387581 134) :=
  interval_power 3387581 134 2 1841 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain5 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3387581 134) :=
  intervalExcluded_join _ (bridgeEnd 4217729 132) _ _ prefixChain4 prefixWindow5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow6 : intervalExcluded (bridgeP 3408527 134) (bridgeEnd 3408527 134) :=
  interval_power 3408527 134 5 1847 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain6 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3408527 134) :=
  intervalExcluded_join _ (bridgeEnd 3387581 134) _ _ prefixChain5 prefixWindow6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow7 : intervalExcluded (bridgeP 3425207 134) (bridgeEnd 3425207 134) :=
  interval_power 3425207 134 5 1851 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain7 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3425207 134) :=
  intervalExcluded_join _ (bridgeEnd 3408527 134) _ _ prefixChain6 prefixWindow7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow8 : intervalExcluded (bridgeP 2237369 138) (bridgeEnd 2237369 138) :=
  interval_power 2237369 138 2 1496 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain8 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2237369 138) :=
  intervalExcluded_join _ (bridgeEnd 3425207 134) _ _ prefixChain7 prefixWindow8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow9 : intervalExcluded (bridgeP 3467759 134) (bridgeEnd 3467759 134) :=
  interval_power 3467759 134 11 1863 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain9 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3467759 134) :=
  intervalExcluded_join _ (bridgeEnd 2237369 138) _ _ prefixChain8 prefixWindow9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow10 : intervalExcluded (bridgeP 4375883 132) (bridgeEnd 4375883 132) :=
  interval_power 4375883 132 5 2092 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain10 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4375883 132) :=
  intervalExcluded_join _ (bridgeEnd 3467759 134) _ _ prefixChain9 prefixWindow10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow11 : intervalExcluded (bridgeP 3507941 134) (bridgeEnd 3507941 134) :=
  interval_power 3507941 134 2 1873 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain11 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3507941 134) :=
  intervalExcluded_join _ (bridgeEnd 4375883 132) _ _ prefixChain10 prefixWindow11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow12 : intervalExcluded (bridgeP 11797691 124) (bridgeEnd 11797691 124) :=
  interval_power 11797691 124 5 3435 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain12 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 11797691 124) :=
  intervalExcluded_join _ (bridgeEnd 3507941 134) _ _ prefixChain11 prefixWindow12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow13 : intervalExcluded (bridgeP 2853083 136) (bridgeEnd 2853083 136) :=
  interval_power 2853083 136 5 1690 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain13 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2853083 136) :=
  intervalExcluded_join _ (bridgeEnd 11797691 124) _ _ prefixChain12 prefixWindow13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow14 : intervalExcluded (bridgeP 4473473 132) (bridgeEnd 4473473 132) :=
  interval_power 4473473 132 2 2116 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain14 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4473473 132) :=
  intervalExcluded_join _ (bridgeEnd 2853083 136) _ _ prefixChain13 prefixWindow14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow15 : intervalExcluded (bridgeP 9285977 126) (bridgeEnd 9285977 126) :=
  interval_power 9285977 126 2 3048 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain15 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 9285977 126) :=
  intervalExcluded_join _ (bridgeEnd 4473473 132) _ _ prefixChain14 prefixWindow15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow16 : intervalExcluded (bridgeP 2339969 138) (bridgeEnd 2339969 138) :=
  interval_power 2339969 138 2 1530 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain16 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2339969 138) :=
  intervalExcluded_join _ (bridgeEnd 9285977 126) _ _ prefixChain15 prefixWindow16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow17 : intervalExcluded (bridgeP 2918231 136) (bridgeEnd 2918231 136) :=
  interval_power 2918231 136 5 1709 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain17 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2918231 136) :=
  intervalExcluded_join _ (bridgeEnd 2339969 138) _ _ prefixChain16 prefixWindow17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow18 : intervalExcluded (bridgeP 2932679 136) (bridgeEnd 2932679 136) :=
  interval_power 2932679 136 11 1713 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain18 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2932679 136) :=
  intervalExcluded_join _ (bridgeEnd 2918231 136) _ _ prefixChain17 prefixWindow18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow19 : intervalExcluded (bridgeP 3682961 134) (bridgeEnd 3682961 134) :=
  interval_power 3682961 134 2 1920 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain19 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3682961 134) :=
  intervalExcluded_join _ (bridgeEnd 2932679 136) _ _ prefixChain18 prefixWindow19 (by decide +kernel)

#print axioms prefixChain19
end Erdos287
