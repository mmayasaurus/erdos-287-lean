module

public import NineteenthCandidate
public import EighteenthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem nineteenthOverlap : nineteenthCut+1 ≤ eighteenthU+1 := by decide +kernel
theorem nineteenthExtension : eighteenthU < nineteenthU := by decide +kernel
theorem nineteenthJoin (h : intervalExcluded 2 fifteenthInput) : intervalExcluded 2 nineteenthU :=
  intervalExcluded_join _ _ _ _ (eighteenthJoin h) nineteenthWindow nineteenthOverlap
#print axioms nineteenthJoin
end Erdos287
