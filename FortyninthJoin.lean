module

public import FortyninthCandidate
public import FortyeighthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortyninthOverlap : fortyninthCut+1 ≤ fortyeighthU+1 := by decide +kernel
theorem fortyninthExtension : fortyeighthU < fortyninthU := by decide +kernel
theorem fortyninthJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fortyninthU :=
  intervalExcluded_join _ _ _ _ (fortyeighthJoin h) fortyninthWindow fortyninthOverlap
#print axioms fortyninthJoin
end Erdos287
