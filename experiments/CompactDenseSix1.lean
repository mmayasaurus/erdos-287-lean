import CompactDenseWitnessTable
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
def denseSixRows1:List (List ℕ):=
[[], [], [], [], [], [], [], [], [126, 656, 275, 75, 778, 213, 610, 802, 644, 668, 625, 11, 643, 803, 282, 775], [], [713, 117, 4, 732, 678, 66, 50, 522, 336, 722, 152, 327, 630, 148, 297, 486], [], [], [], [150, 550, 497, 382, 394, 599, 693, 239, 515, 339, 48, 333, 613, 169, 303, 258], [], [191, 165, 554, 754, 262, 430, 687, 270, 569, 534, 396, 818, 40, 328, 268, 124], [], [], [], [], [], [], [], [], [], [615, 359, 4, 653, 247, 470, 712, 614, 548, 633, 568, 92, 259, 264, 692, 32], [], [], [], [], []]
theorem denseSixTable1:denseTableCheck 813 denseSixRows1=true:=by decide +kernel
theorem denseSixLength1:denseSixRows1.length=32:=by decide +kernel
#print axioms denseSixTable1
end Erdos287.FreeLayerLift
