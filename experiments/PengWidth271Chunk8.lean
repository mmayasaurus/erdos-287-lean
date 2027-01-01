import PengWidth271Chunk7
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk8:List (List ℕ):=[[163, 343, 223, 175, 143, 271, 399], [259, 247, 319, 175, 143, 271, 399], [283, 295, 223, 367, 143, 271, 399], [379, 199, 319, 367, 143, 271, 399], [171, 135, 351, 207, 143, 271, 399], [363, 255, 303, 207, 143, 271, 399], [183, 255, 303, 207, 143, 271, 399], [371, 407, 191, 335, 143, 271, 399]]
def peng271Out8:List (List ℕ):=[[217, 163, 343, 223, 175, 143, 271, 399], [325, 379, 199, 319, 367, 143, 271, 399]]
theorem peng271_chunk8:peng271Step peng271Chunk8 1=peng271Out8:=by
  unfold peng271Step peng271Chunk8 peng271Out8 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk8
end Erdos287
