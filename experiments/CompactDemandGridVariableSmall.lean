import CompactDemandGridVariableExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def variableSmallA:Finset (ZMod 31):={0,3,12,15,27}
def variableSmallL (a:ZMod 31):ℕ :=
  if a=0 then 10 else if a=3 then 2 else if a=12 then 3 else if a=15 then 7 else 6
theorem variable_small_sum:
    (∑ a∈variableSmallA,circularVariableLength 31 variableSmallA variableSmallL a)=24 := by
  decide +kernel
theorem variable_small_card:
    (variableSmallA.biUnion (fun a=>circularForwardBlock 31 a (variableSmallL a))).card=24 :=
  (variable_blocks_exact 31 variableSmallA variableSmallL (by decide +kernel)).trans variable_small_sum
#print axioms variable_small_card
end Erdos287
