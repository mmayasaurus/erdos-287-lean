import PengWidth271Chunk2
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk3:List (List ℕ):=[[211, 151, 319, 175, 207, 143, 271], [67, 247, 319, 175, 207, 143, 271], [347, 167, 95, 239, 207, 143, 271], [203, 263, 95, 239, 207, 143, 271], [251, 71, 191, 239, 207, 143, 271], [251, 215, 191, 239, 207, 143, 271], [107, 215, 287, 239, 207, 143, 271], [219, 135, 63, 303, 207, 143, 271]]
def peng271Out3:List (List ℕ):=[[377, 107, 215, 287, 239, 207, 143, 271], [153, 219, 135, 63, 303, 207, 143, 271]]
theorem peng271_chunk3:peng271Step peng271Chunk3 1=peng271Out3:=by
  unfold peng271Step peng271Chunk3 peng271Out3 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk3
end Erdos287
