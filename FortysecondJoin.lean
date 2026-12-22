module

public import FortysecondCandidate
public import FortyfirstJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortysecondOverlap : fortysecondCut+1 ≤ fortyfirstU+1 := by decide +kernel
theorem fortysecondExtension : fortyfirstU < fortysecondU := by decide +kernel
theorem fortysecondJoin (h : intervalExcluded 2 fortiethInput) : intervalExcluded 2 fortysecondU :=
  intervalExcluded_join _ _ _ _ (fortyfirstJoin h) fortysecondWindow fortysecondOverlap
#print axioms fortysecondJoin
end Erdos287
