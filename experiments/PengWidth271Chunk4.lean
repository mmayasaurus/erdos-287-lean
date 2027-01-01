import PengWidth271Chunk3
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk4:List (List ℕ):=[[243, 183, 63, 303, 207, 143, 271], [315, 183, 63, 303, 207, 143, 271], [75, 279, 63, 303, 207, 143, 271], [243, 279, 63, 303, 207, 143, 271], [195, 183, 159, 303, 207, 143, 271], [307, 199, 127, 367, 207, 143, 271], [307, 247, 127, 367, 207, 143, 271], [347, 119, 191, 111, 335, 143, 271]]
def peng271Out4:List (List ℕ):=[[153, 315, 183, 63, 303, 207, 143, 271], [189, 315, 183, 63, 303, 207, 143, 271], [157, 307, 199, 127, 367, 207, 143, 271], [325, 307, 247, 127, 367, 207, 143, 271]]
theorem peng271_chunk4:peng271Step peng271Chunk4 1=peng271Out4:=by
  unfold peng271Step peng271Chunk4 peng271Out4 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk4
end Erdos287
