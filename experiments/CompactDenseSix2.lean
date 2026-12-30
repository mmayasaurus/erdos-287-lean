import CompactDenseWitnessTable
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
def denseSixRows2:List (List ℕ):=
[[], [], [], [], [], [], [], [], [459, 511, 570, 233, 90, 632, 780, 377, 736, 535, 382, 364, 740, 300, 405, 295], [], [], [], [151, 190, 853, 123, 743, 261, 166, 88, 383, 748, 585, 676, 575, 69, 839, 25], [], [312, 285, 688, 595, 82, 89, 418, 840, 697, 676, 137, 569, 91, 545, 791, 465], [], [], [], [460, 246, 4, 384, 51, 587, 497, 821, 458, 424, 93, 402, 618, 417, 694, 674], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem denseSixTable2:denseTableCheck 845 denseSixRows2=true:=by decide +kernel
theorem denseSixLength2:denseSixRows2.length=32:=by decide +kernel
#print axioms denseSixTable2
end Erdos287.FreeLayerLift
