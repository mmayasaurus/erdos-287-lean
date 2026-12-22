module

public import TwelfthCandidate
public import EleventhJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem twelfthOverlap : twelfthCut+1 ≤ eleventhU+1 := by decide +kernel
theorem twelfthExtension : eleventhU < twelfthU := by decide +kernel
theorem twelfthJoin (h : intervalExcluded 2 ninthInput) : intervalExcluded 2 twelfthU :=
  intervalExcluded_join _ _ _ _ (eleventhJoin h) twelfthWindow twelfthOverlap
#print axioms twelfthJoin
end Erdos287
