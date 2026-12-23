module
public import DeletionCounts1409
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 1409) := ⟨by decide⟩
/-- The precise short-sum witness in the new Rosa count identity. -/
theorem rosa_short_count_1409 :
    ((1/7:ZMod 1409)+(1/9:ZMod 1409)+(1/15:ZMod 1409))=385 ∧
    -((1/13:ZMod 1409)+(1/17:ZMod 1409))=121 := by decide +kernel
#print axioms rosa_short_count_1409
end Erdos287
