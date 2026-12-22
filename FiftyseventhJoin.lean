module

public import FiftyseventhCandidate
public import FiftysixthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fiftyseventhOverlap : fiftyseventhCut+1 ≤ fiftysixthU+1 := by decide +kernel
theorem fiftyseventhExtension : fiftysixthU < fiftyseventhU := by decide +kernel
theorem fiftyseventhJoin (h : intervalExcluded 2 fortysixthInput) : intervalExcluded 2 fiftyseventhU :=
  intervalExcluded_join _ _ _ _ (fiftysixthJoin h) fiftyseventhWindow fiftyseventhOverlap
#print axioms fiftyseventhJoin
end Erdos287
