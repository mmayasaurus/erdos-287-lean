import PengWidth271Chunk4
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk5:List (List ℕ):=[[315, 167, 95, 239, 335, 143, 271], [299, 119, 159, 239, 335, 143, 271], [371, 327, 191, 239, 335, 143, 271], [291, 71, 287, 239, 335, 143, 271], [395, 135, 287, 239, 335, 143, 271], [75, 215, 287, 239, 335, 143, 271], [179, 279, 287, 239, 335, 143, 271], [107, 327, 287, 239, 335, 143, 271]]
def peng271Out5:List (List ℕ):=[[389, 299, 119, 159, 239, 335, 143, 271]]
theorem peng271_chunk5:peng271Step peng271Chunk5 1=peng271Out5:=by
  unfold peng271Step peng271Chunk5 peng271Out5 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk5
end Erdos287
