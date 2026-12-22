module

public import BridgeCore
public import LowerBatch54

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow54 : intervalExcluded (bridgeP 2966189 150) (bridgeEnd 2966189 150) :=
  interval_power 2966189 150 2 1723 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain54 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2966189 150) :=
  intervalExcluded_join _ (bridgeEnd 3601523 148) _ _ lowerChain53 lowerWindow54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow55 : intervalExcluded (bridgeP 2452721 152) (bridgeEnd 2452721 152) :=
  interval_power 2452721 152 2 1567 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain55 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2452721 152) :=
  intervalExcluded_join _ (bridgeEnd 2966189 150) _ _ lowerChain54 lowerWindow55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow56 : intervalExcluded (bridgeP 3664709 148) (bridgeEnd 3664709 148) :=
  interval_power 3664709 148 2 1915 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain56 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3664709 148) :=
  intervalExcluded_join _ (bridgeEnd 2452721 152) _ _ lowerChain55 lowerWindow56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow57 : intervalExcluded (bridgeP 4531799 146) (bridgeEnd 4531799 146) :=
  interval_power 4531799 146 11 2129 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain57 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4531799 146) :=
  intervalExcluded_join _ (bridgeEnd 3664709 148) _ _ lowerChain56 lowerWindow57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow58 : intervalExcluded (bridgeP 3034511 150) (bridgeEnd 3034511 150) :=
  interval_power 3034511 150 5 1742 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain58 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3034511 150) :=
  intervalExcluded_join _ (bridgeEnd 4531799 146) _ _ lowerChain57 lowerWindow58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow59 : intervalExcluded (bridgeP 3052079 150) (bridgeEnd 3052079 150) :=
  interval_power 3052079 150 17 1748 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain59 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3052079 150) :=
  intervalExcluded_join _ (bridgeEnd 3034511 150) _ _ lowerChain58 lowerWindow59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow60 : intervalExcluded (bridgeP 2526851 152) (bridgeEnd 2526851 152) :=
  interval_power 2526851 152 5 1590 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain60 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2526851 152) :=
  intervalExcluded_join _ (bridgeEnd 3052079 150) _ _ lowerChain59 lowerWindow60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow61 : intervalExcluded (bridgeP 4640171 146) (bridgeEnd 4640171 146) :=
  interval_power 4640171 146 5 2155 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain61 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 4640171 146) :=
  intervalExcluded_join _ (bridgeEnd 2526851 152) _ _ lowerChain60 lowerWindow61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow62 : intervalExcluded (bridgeP 3797723 148) (bridgeEnd 3797723 148) :=
  interval_power 3797723 148 5 1949 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain62 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3797723 148) :=
  intervalExcluded_join _ (bridgeEnd 4640171 146) _ _ lowerChain61 lowerWindow62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow63 : intervalExcluded (bridgeP 2567519 152) (bridgeEnd 2567519 152) :=
  interval_power 2567519 152 13 1603 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain63 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2567519 152) :=
  intervalExcluded_join _ (bridgeEnd 3797723 148) _ _ lowerChain62 lowerWindow63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow64 : intervalExcluded (bridgeP 2580173 152) (bridgeEnd 2580173 152) :=
  interval_power 2580173 152 2 1607 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain64 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 2580173 152) :=
  intervalExcluded_join _ (bridgeEnd 2567519 152) _ _ lowerChain63 lowerWindow64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWindow65 : intervalExcluded (bridgeP 3860189 148) (bridgeEnd 3860189 148) :=
  interval_power 3860189 148 2 1965 3500
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lowerChain65 : intervalExcluded (bridgeP 112660451 118) (bridgeEnd 3860189 148) :=
  intervalExcluded_join _ (bridgeEnd 2580173 152) _ _ lowerChain64 lowerWindow65 (by decide +kernel)

#print axioms lowerChain65
end Erdos287
