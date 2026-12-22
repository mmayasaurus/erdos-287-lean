module

public import BridgeCore
public import PrefixBatch100

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow100 : intervalExcluded (bridgeP 4800659 136) (bridgeEnd 4800659 136) :=
  interval_power 4800659 136 7 2192 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain100 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4800659 136) :=
  intervalExcluded_join _ (bridgeEnd 3824669 138) _ _ prefixChain99 prefixWindow100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow101 : intervalExcluded (bridgeP 3108293 140) (bridgeEnd 3108293 140) :=
  interval_power 3108293 140 2 1764 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain101 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3108293 140) :=
  intervalExcluded_join _ (bridgeEnd 4800659 136) _ _ prefixChain100 prefixWindow101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow102 : intervalExcluded (bridgeP 2537669 142) (bridgeEnd 2537669 142) :=
  interval_power 2537669 142 2 1594 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain102 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2537669 142) :=
  intervalExcluded_join _ (bridgeEnd 3108293 140) _ _ prefixChain101 prefixWindow102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow103 : intervalExcluded (bridgeP 4874069 136) (bridgeEnd 4874069 136) :=
  interval_power 4874069 136 2 2208 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain103 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4874069 136) :=
  intervalExcluded_join _ (bridgeEnd 2537669 142) _ _ prefixChain102 prefixWindow103 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow104 : intervalExcluded (bridgeP 3171071 140) (bridgeEnd 3171071 140) :=
  interval_power 3171071 140 5 1781 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain104 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3171071 140) :=
  intervalExcluded_join _ (bridgeEnd 4874069 136) _ _ prefixChain103 prefixWindow104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow105 : intervalExcluded (bridgeP 3960329 138) (bridgeEnd 3960329 138) :=
  interval_power 3960329 138 2 1991 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain105 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3960329 138) :=
  intervalExcluded_join _ (bridgeEnd 3171071 140) _ _ prefixChain104 prefixWindow105 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow106 : intervalExcluded (bridgeP 2594777 142) (bridgeEnd 2594777 142) :=
  interval_power 2594777 142 2 1611 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain106 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2594777 142) :=
  intervalExcluded_join _ (bridgeEnd 3960329 138) _ _ prefixChain105 prefixWindow106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow107 : intervalExcluded (bridgeP 4987901 136) (bridgeEnd 4987901 136) :=
  interval_power 4987901 136 2 2234 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain107 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4987901 136) :=
  intervalExcluded_join _ (bridgeEnd 2594777 142) _ _ prefixChain106 prefixWindow107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow108 : intervalExcluded (bridgeP 2626049 142) (bridgeEnd 2626049 142) :=
  interval_power 2626049 142 2 1621 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain108 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2626049 142) :=
  intervalExcluded_join _ (bridgeEnd 4987901 136) _ _ prefixChain107 prefixWindow108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow109 : intervalExcluded (bridgeP 8034569 132) (bridgeEnd 8034569 132) :=
  interval_power 8034569 132 2 2835 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain109 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 8034569 132) :=
  intervalExcluded_join _ (bridgeEnd 2626049 142) _ _ prefixChain108 prefixWindow109 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow110 : intervalExcluded (bridgeP 4071401 138) (bridgeEnd 4071401 138) :=
  interval_power 4071401 138 2 2018 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain110 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4071401 138) :=
  intervalExcluded_join _ (bridgeEnd 8034569 132) _ _ prefixChain109 prefixWindow110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow111 : intervalExcluded (bridgeP 3294191 140) (bridgeEnd 3294191 140) :=
  interval_power 3294191 140 5 1815 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain111 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3294191 140) :=
  intervalExcluded_join _ (bridgeEnd 4071401 138) _ _ prefixChain110 prefixWindow111 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow112 : intervalExcluded (bridgeP 3313571 140) (bridgeEnd 3313571 140) :=
  interval_power 3313571 140 5 1821 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain112 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3313571 140) :=
  intervalExcluded_join _ (bridgeEnd 3294191 140) _ _ prefixChain111 prefixWindow112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow113 : intervalExcluded (bridgeP 4133837 138) (bridgeEnd 4133837 138) :=
  interval_power 4133837 138 2 2034 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain113 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4133837 138) :=
  intervalExcluded_join _ (bridgeEnd 3313571 140) _ _ prefixChain112 prefixWindow113 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow114 : intervalExcluded (bridgeP 2210261 144) (bridgeEnd 2210261 144) :=
  interval_power 2210261 144 2 1487 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain114 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 2210261 144) :=
  intervalExcluded_join _ (bridgeEnd 4133837 138) _ _ prefixChain113 prefixWindow114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow115 : intervalExcluded (bridgeP 8315999 132) (bridgeEnd 8315999 132) :=
  interval_power 8315999 132 13 2884 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain115 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 8315999 132) :=
  intervalExcluded_join _ (bridgeEnd 2210261 144) _ _ prefixChain114 prefixWindow115 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow116 : intervalExcluded (bridgeP 3380213 140) (bridgeEnd 3380213 140) :=
  interval_power 3380213 140 2 1839 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain116 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3380213 140) :=
  intervalExcluded_join _ (bridgeEnd 8315999 132) _ _ prefixChain115 prefixWindow116 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow117 : intervalExcluded (bridgeP 3397763 140) (bridgeEnd 3397763 140) :=
  interval_power 3397763 140 5 1844 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain117 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 3397763 140) :=
  intervalExcluded_join _ (bridgeEnd 3380213 140) _ _ prefixChain116 prefixWindow117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow118 : intervalExcluded (bridgeP 4238687 138) (bridgeEnd 4238687 138) :=
  interval_power 4238687 138 5 2059 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain118 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4238687 138) :=
  intervalExcluded_join _ (bridgeEnd 3397763 140) _ _ prefixChain117 prefixWindow118 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixWindow119 : intervalExcluded (bridgeP 4265969 138) (bridgeEnd 4265969 138) :=
  interval_power 4265969 138 2 2066 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prefixChain119 : intervalExcluded (bridgeP 24875141 118) (bridgeEnd 4265969 138) :=
  intervalExcluded_join _ (bridgeEnd 4238687 138) _ _ prefixChain118 prefixWindow119 (by decide +kernel)

#print axioms prefixChain119
end Erdos287
