import CompactDenseWitnessTable
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
def denseSixRows3:List (List ℕ):=
[[337, 350, 586, 399, 231, 260, 827, 408, 344, 446, 576, 269, 391, 453, 629, 82], [], [], [], [518, 489, 877, 504, 59, 230, 398, 226, 300, 817, 56, 211, 290, 557, 473, 154], [], [401, 293, 354, 272, 715, 670, 549, 628, 200, 333, 256, 195, 748, 76, 341, 559], [], [], [], [118, 633, 4, 99, 522, 284, 27, 65, 163, 109, 41, 802, 11, 309, 631, 490], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [247, 301, 545, 698, 864, 438, 711, 766, 291, 461, 539, 483, 779, 751, 18, 25], []]
theorem denseSixTable3:denseTableCheck 877 denseSixRows3=true:=by decide +kernel
theorem denseSixLength3:denseSixRows3.length=32:=by decide +kernel
#print axioms denseSixTable3
end Erdos287.FreeLayerLift
