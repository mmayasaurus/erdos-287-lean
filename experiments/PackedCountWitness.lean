module
public import DeletionCountDP
public import RequestBitset
@[expose] public section
namespace Erdos287
/-- A short direct check of the 1409 joint request is supplied
independently of count packing and of any abstract deletion-table axioms. -/
theorem direct_1409_joint : (requestBits 1409 12252240 [13,17] (List.range' 1 18)).testBit 0=true := by decide +kernel
-- Explicit retained subset.
theorem witness_1409 : 1409 ∣ ([2, 3, 10, 13, 14, 16, 17].map (fun c=>12252240/c)).sum := by decide +kernel
#print axioms direct_1409_joint
#print axioms witness_1409
end Erdos287
