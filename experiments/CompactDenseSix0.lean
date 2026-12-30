import CompactDenseWitnessTable
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
def denseSixRows0:List (List ℕ):=
[[], [], [], [], [], [], [572, 261, 473, 303, 300, 760, 149, 140, 401, 271, 673, 368, 213, 347, 39, 130], [], [], [], [], [], [], [], [], [], [61, 318, 267, 580, 168, 561, 410, 482, 297, 689, 690, 457, 605, 219, 153, 730], [], [], [], [], [], [], [], [], [], [], [], [449, 805, 694, 216, 774, 235, 332, 155, 206, 167, 114, 594, 372, 247, 110, 707], [], [442, 269, 163, 437, 425, 112, 570, 739, 199, 718, 623, 632, 105, 750, 530, 67], []]
theorem denseSixTable0:denseTableCheck 781 denseSixRows0=true:=by decide +kernel
theorem denseSixLength0:denseSixRows0.length=32:=by decide +kernel
#print axioms denseSixTable0
end Erdos287.FreeLayerLift
