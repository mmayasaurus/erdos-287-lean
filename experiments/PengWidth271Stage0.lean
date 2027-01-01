import PengWidth271Stage1
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Stage0:List (List ℕ):=[]
theorem peng271_step0:peng271Step peng271Stage1 0=peng271Stage0:=by
  unfold peng271Step peng271Stage1 peng271Stage0 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_step0
theorem peng271_no_nine_stage0 : peng271Stage0.all (fun s=>s.length<9)=true := by
  unfold peng271Stage0
  decide +kernel
#print axioms peng271_no_nine_stage0
end Erdos287
