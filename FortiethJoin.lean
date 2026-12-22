module

public import FortiethCandidate
public import ThirtyninthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem fortiethOverlap : fortiethCut+1 ≤ thirtyninthU+1 := by decide +kernel
theorem fortiethExtension : thirtyninthU < fortiethU := by decide +kernel
theorem fortiethJoin (h : intervalExcluded 2 thirtyseventhInput) : intervalExcluded 2 fortiethU :=
  intervalExcluded_join _ _ _ _ (thirtyninthJoin h) fortiethWindow fortiethOverlap
#print axioms fortiethJoin
end Erdos287
