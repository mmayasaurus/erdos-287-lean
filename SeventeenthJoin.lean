module

public import SeventeenthCandidate
public import SixteenthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem seventeenthOverlap : seventeenthCut+1 ≤ sixteenthU+1 := by decide +kernel
theorem seventeenthExtension : sixteenthU < seventeenthU := by decide +kernel
theorem seventeenthJoin (h : intervalExcluded 2 fifteenthInput) : intervalExcluded 2 seventeenthU :=
  intervalExcluded_join _ _ _ _ (sixteenthJoin h) seventeenthWindow seventeenthOverlap
#print axioms seventeenthJoin
end Erdos287
