module

public import ThirtyfirstCandidate
public import ThirtiethJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem thirtyfirstOverlap : thirtyfirstCut+1 ≤ thirtiethU+1 := by decide +kernel
theorem thirtyfirstExtension : thirtiethU < thirtyfirstU := by decide +kernel
theorem thirtyfirstJoin (h : intervalExcluded 2 twentyninthInput) : intervalExcluded 2 thirtyfirstU :=
  intervalExcluded_join _ _ _ _ (thirtiethJoin h) thirtyfirstWindow thirtyfirstOverlap
#print axioms thirtyfirstJoin
end Erdos287
