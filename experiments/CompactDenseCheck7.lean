import CompactDenseFiniteProbe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
theorem denseCheck7:denseFiniteCheck 909 1037=true:=by decide +kernel
#print axioms denseCheck7
end Erdos287.FreeLayerLift
