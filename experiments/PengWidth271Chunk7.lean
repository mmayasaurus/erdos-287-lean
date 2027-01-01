import PengWidth271Chunk6
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk7:List (List ℕ):=[[315, 343, 351, 303, 207, 143, 399], [267, 327, 255, 367, 207, 143, 399], [275, 215, 287, 175, 335, 143, 399], [227, 199, 191, 239, 335, 143, 399], [259, 359, 287, 239, 335, 143, 399], [131, 167, 319, 239, 335, 143, 399], [251, 359, 319, 239, 335, 143, 399], [299, 407, 319, 239, 335, 143, 399]]
def peng271Out7:List (List ℕ):=[[237, 267, 327, 255, 367, 207, 143, 399], [381, 267, 327, 255, 367, 207, 143, 399], [161, 275, 215, 287, 175, 335, 143, 399], [305, 275, 215, 287, 175, 335, 143, 399]]
theorem peng271_chunk7:peng271Step peng271Chunk7 1=peng271Out7:=by
  unfold peng271Step peng271Chunk7 peng271Out7 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk7
end Erdos287
