import PengWidth271Chunk1
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk2:List (List ℕ):=[[171, 135, 351, 111, 207, 143, 271], [339, 135, 351, 111, 207, 143, 271], [99, 231, 351, 111, 207, 143, 271], [171, 231, 351, 111, 207, 143, 271], [195, 279, 351, 111, 207, 143, 271], [307, 199, 127, 175, 207, 143, 271], [163, 199, 223, 175, 207, 143, 271], [163, 343, 223, 175, 207, 143, 271]]
def peng271Out2:List (List ℕ):=[[225, 99, 231, 351, 111, 207, 143, 271], [261, 99, 231, 351, 111, 207, 143, 271], [261, 195, 279, 351, 111, 207, 143, 271], [37, 307, 199, 127, 175, 207, 143, 271]]
theorem peng271_chunk2:peng271Step peng271Chunk2 1=peng271Out2:=by
  unfold peng271Step peng271Chunk2 peng271Out2 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk2
end Erdos287
