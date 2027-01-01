import PengWidth271Chunk5
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk6:List (List ℕ):=[[219, 359, 287, 239, 335, 143, 271], [339, 359, 287, 239, 335, 143, 271], [323, 359, 287, 303, 335, 143, 271], [299, 263, 383, 303, 335, 143, 271], [243, 135, 223, 303, 207, 143, 399], [291, 183, 223, 303, 207, 143, 399], [411, 375, 223, 303, 207, 143, 399], [283, 183, 255, 303, 207, 143, 399]]
def peng271Out6:List (List ℕ):=[]
theorem peng271_chunk6:peng271Step peng271Chunk6 1=peng271Out6:=by
  unfold peng271Step peng271Chunk6 peng271Out6 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk6
end Erdos287
