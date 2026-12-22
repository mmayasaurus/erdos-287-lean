module

public import FiftiethCandidate
public import FortyninthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftiethOverlap : fiftiethCut+1 ≤ fortyninthU+1 := by decide +kernel
theorem fiftiethExtension : fortyninthU < fiftiethU := by decide +kernel
theorem fiftiethJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftiethU :=
  intervalExcluded_join _ _ _ _ (fortyninthJoin h) fiftiethWindow fiftiethOverlap
#print axioms fiftiethJoin
end Erdos287
