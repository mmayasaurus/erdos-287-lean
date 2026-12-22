module

public import EleventhCandidate
public import TenthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem eleventhOverlap : eleventhCut+1 ≤ tenthU+1 := by decide +kernel
theorem eleventhExtension : tenthU < eleventhU := by decide +kernel
theorem eleventhJoin (h : intervalExcluded 2 ninthInput) : intervalExcluded 2 eleventhU :=
  intervalExcluded_join _ _ _ _ (tenthJoin h) eleventhWindow eleventhOverlap
#print axioms eleventhJoin
end Erdos287
