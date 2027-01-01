import PengWidth271Chunk0
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk1:List (List ℕ):=[[123, 343, 127, 175, 79, 143, 271], [43, 87, 223, 175, 79, 143, 271], [115, 295, 255, 175, 79, 143, 271], [99, 247, 319, 175, 79, 143, 271], [67, 295, 223, 303, 79, 143, 271], [107, 167, 287, 47, 207, 143, 271], [107, 215, 287, 47, 207, 143, 271], [219, 231, 255, 111, 207, 143, 271]]
def peng271Out1:List (List ℕ):=[[25, 115, 295, 255, 175, 79, 143, 271], [89, 107, 167, 287, 47, 207, 143, 271], [257, 107, 215, 287, 47, 207, 143, 271]]
theorem peng271_chunk1:peng271Step peng271Chunk1 1=peng271Out1:=by
  unfold peng271Step peng271Chunk1 peng271Out1 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk1
end Erdos287
