module

public import BridgeCore
public import LowerBatch174

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow174 : intervalExcluded (bridgeP 8630591 146) (bridgeEnd 8630591 146) :=
  interval_power 8630591 146 5 2938 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain174 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 8630591 146) :=
  intervalExcluded_join _ (bridgeEnd 2570717 158) _ _ lowerChain173 lowerWindow174 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow175 : intervalExcluded (bridgeP 3795401 154) (bridgeEnd 3795401 154) :=
  interval_power 3795401 154 2 1949 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain175 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3795401 154) :=
  intervalExcluded_join _ (bridgeEnd 8630591 146) _ _ lowerChain174 lowerWindow175 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow176 : intervalExcluded (bridgeP 3816737 154) (bridgeEnd 3816737 154) :=
  interval_power 3816737 154 2 1954 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain176 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3816737 154) :=
  intervalExcluded_join _ (bridgeEnd 3795401 154) _ _ lowerChain175 lowerWindow176 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow177 : intervalExcluded (bridgeP 4676141 152) (bridgeEnd 4676141 152) :=
  interval_power 4676141 152 2 2163 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain177 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4676141 152) :=
  intervalExcluded_join _ (bridgeEnd 3816737 154) _ _ lowerChain176 lowerWindow177 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow178 : intervalExcluded (bridgeP 3856001 154) (bridgeEnd 3856001 154) :=
  interval_power 3856001 154 2 1964 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain178 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3856001 154) :=
  intervalExcluded_join _ (bridgeEnd 4676141 152) _ _ lowerChain177 lowerWindow178 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow179 : intervalExcluded (bridgeP 3198743 156) (bridgeEnd 3198743 156) :=
  interval_power 3198743 156 5 1789 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain179 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3198743 156) :=
  intervalExcluded_join _ (bridgeEnd 3856001 154) _ _ lowerChain178 lowerWindow179 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow180 : intervalExcluded (bridgeP 2659247 158) (bridgeEnd 2659247 158) :=
  interval_power 2659247 158 5 1631 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain180 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2659247 158) :=
  intervalExcluded_join _ (bridgeEnd 3198743 156) _ _ lowerChain179 lowerWindow180 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow181 : intervalExcluded (bridgeP 4771181 152) (bridgeEnd 4771181 152) :=
  interval_power 4771181 152 2 2185 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain181 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4771181 152) :=
  intervalExcluded_join _ (bridgeEnd 2659247 158) _ _ lowerChain180 lowerWindow181 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow182 : intervalExcluded (bridgeP 3931307 154) (bridgeEnd 3931307 154) :=
  interval_power 3931307 154 5 1983 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain182 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3931307 154) :=
  intervalExcluded_join _ (bridgeEnd 4771181 152) _ _ lowerChain181 lowerWindow182 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow183 : intervalExcluded (bridgeP 3954719 154) (bridgeEnd 3954719 154) :=
  interval_power 3954719 154 13 1989 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain183 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3954719 154) :=
  intervalExcluded_join _ (bridgeEnd 3931307 154) _ _ lowerChain182 lowerWindow183 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow184 : intervalExcluded (bridgeP 2712539 158) (bridgeEnd 2712539 158) :=
  interval_power 2712539 158 13 1647 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain184 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2712539 158) :=
  intervalExcluded_join _ (bridgeEnd 3954719 154) _ _ lowerChain183 lowerWindow184 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow185 : intervalExcluded (bridgeP 2728841 158) (bridgeEnd 2728841 158) :=
  interval_power 2728841 158 2 1652 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain185 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2728841 158) :=
  intervalExcluded_join _ (bridgeEnd 2712539 158) _ _ lowerChain184 lowerWindow185 (by decide +kernel)

#print axioms lowerChain185
end Erdos287
