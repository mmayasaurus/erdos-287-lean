import PengWidth271Chunk9
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Stage1:List (List ℕ):=[[25, 115, 295, 255, 175, 79, 143, 271], [89, 107, 167, 287, 47, 207, 143, 271], [257, 107, 215, 287, 47, 207, 143, 271], [225, 99, 231, 351, 111, 207, 143, 271], [261, 99, 231, 351, 111, 207, 143, 271], [261, 195, 279, 351, 111, 207, 143, 271], [37, 307, 199, 127, 175, 207, 143, 271], [377, 107, 215, 287, 239, 207, 143, 271], [153, 219, 135, 63, 303, 207, 143, 271], [153, 315, 183, 63, 303, 207, 143, 271], [189, 315, 183, 63, 303, 207, 143, 271], [157, 307, 199, 127, 367, 207, 143, 271], [325, 307, 247, 127, 367, 207, 143, 271], [389, 299, 119, 159, 239, 335, 143, 271], [237, 267, 327, 255, 367, 207, 143, 399], [381, 267, 327, 255, 367, 207, 143, 399], [161, 275, 215, 287, 175, 335, 143, 399], [305, 275, 215, 287, 175, 335, 143, 399], [217, 163, 343, 223, 175, 143, 271, 399], [325, 379, 199, 319, 367, 143, 271, 399]]
theorem peng271_step1:peng271Step peng271Stage2 1=peng271Stage1:=by
  have he:peng271Stage2=peng271Chunk0 ++ peng271Chunk1 ++ peng271Chunk2 ++ peng271Chunk3 ++ peng271Chunk4 ++ peng271Chunk5 ++ peng271Chunk6 ++ peng271Chunk7 ++ peng271Chunk8 ++ peng271Chunk9:=by rfl
  rw [he]
  unfold peng271Step
  simp only [List.flatMap_append]
  change peng271Step peng271Chunk0 1 ++ peng271Step peng271Chunk1 1 ++ peng271Step peng271Chunk2 1 ++ peng271Step peng271Chunk3 1 ++ peng271Step peng271Chunk4 1 ++ peng271Step peng271Chunk5 1 ++ peng271Step peng271Chunk6 1 ++ peng271Step peng271Chunk7 1 ++ peng271Step peng271Chunk8 1 ++ peng271Step peng271Chunk9 1=peng271Stage1
  rw [peng271_chunk0,peng271_chunk1,peng271_chunk2,peng271_chunk3,peng271_chunk4,peng271_chunk5,peng271_chunk6,peng271_chunk7,peng271_chunk8,peng271_chunk9]
  rfl
#print axioms peng271_step1
end Erdos287
