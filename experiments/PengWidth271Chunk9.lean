import PengWidth271Chunk8
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk9:List (List ℕ):=[[179, 287, 239, 335, 143, 271, 399], [359, 287, 239, 335, 143, 271, 399]]
def peng271Out9:List (List ℕ):=[]
theorem peng271_chunk9:peng271Step peng271Chunk9 1=peng271Out9:=by
  unfold peng271Step peng271Chunk9 peng271Out9 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk9
end Erdos287
