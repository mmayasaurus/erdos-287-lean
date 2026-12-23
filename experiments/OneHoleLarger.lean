module
public import RequestBitset
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
def hole547Free : List Nat := ((List.range' 13 13).filter (fun c=>c != 20 && c != 22)).map (fun c=>26771144400/c)
def hole547Target : Nat := (547-((26771144400/20+26771144400/22)%547))%547
theorem hole547_exact : bitReach 547 hole547Free = 2^547-1-2^hole547Target := by decide +kernel
theorem hole547_singleA : (requestBits 547 26771144400 [20] (List.range' 13 13)).testBit 0=true := by decide +kernel
theorem hole547_singleB : (requestBits 547 26771144400 [22] (List.range' 13 13)).testBit 0=true := by decide +kernel
theorem hole547_joint : (requestBits 547 26771144400 [20,22] (List.range' 13 13)).testBit 0=false := by decide +kernel
#print axioms hole547_exact
#print axioms hole547_joint
end Erdos287
