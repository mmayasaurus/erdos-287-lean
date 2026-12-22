module

public import SixthJoin
public import SeventhCandidate

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem seventhOverlap : seventhCut+1 ≤ sixthU+1 := by decide +kernel
theorem seventhExtension : sixthU < seventhU := by decide +kernel
theorem seventhJoin (h : intervalExcluded 2 fifthInput) : intervalExcluded 2 seventhU :=
  intervalExcluded_join _ _ _ _ (sixthJoin h) seventhWindow seventhOverlap
#print axioms seventhJoin
end Erdos287
