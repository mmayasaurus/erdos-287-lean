import CompactDemandGridMissing
import CompactDemandGridVariableSmall
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem variable_small_missing_11:
    (11:ZMod 31)∉variableSmallA.biUnion (fun a=>circularForwardBlock 31 a (variableSmallL a)) := by
  apply (nearest_circular_missing_iff 31 variableSmallA variableSmallL (by decide +kernel)
    11 3 (by decide +kernel) (by decide +kernel)).2
  decide +kernel

theorem variable_small_present_9:
    (9:ZMod 31)∈variableSmallA.biUnion (fun a=>circularForwardBlock 31 a (variableSmallL a)) := by
  apply (nearest_circular_mem_iff 31 variableSmallA variableSmallL (by decide +kernel)
    9 3 (by decide +kernel) (by decide +kernel)).2
  decide +kernel

#print axioms variable_small_missing_11
#print axioms variable_small_present_9
end Erdos287
