import PengWidth271Stage2
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Chunk0:List (List ℕ):=[[115, 151, 31, 111, 79, 143, 271], [91, 55, 127, 111, 79, 143, 271], [75, 55, 127, 175, 79, 143, 271], [195, 55, 127, 175, 79, 143, 271], [307, 87, 127, 175, 79, 143, 271], [235, 135, 127, 175, 79, 143, 271], [339, 199, 127, 175, 79, 143, 271], [19, 279, 127, 175, 79, 143, 271]]
def peng271Out0:List (List ℕ):=[]
theorem peng271_chunk0:peng271Step peng271Chunk0 1=peng271Out0:=by
  unfold peng271Step peng271Chunk0 peng271Out0 peng271Pool peng271Good peng271Pairs
  decide +kernel
#print axioms peng271_chunk0
end Erdos287
