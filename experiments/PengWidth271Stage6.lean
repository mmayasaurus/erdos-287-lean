import PengWidth271Base
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Stage6:List (List ℕ):=[[79, 143, 271], [207, 143, 271], [335, 143, 271], [207, 143, 399], [335, 143, 399], [143, 271, 399], [207, 143, 271, 399], [335, 143, 271, 399]]
theorem peng271_step6:peng271Step peng271Stage7 6=peng271Stage6:=by
  unfold peng271Step peng271Stage7 peng271Stage6 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_step6
end Erdos287
