import CompactDenseFiniteProbe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
theorem denseCheck1:denseFiniteCheck 141 269=true:=by decide +kernel
#print axioms denseCheck1
end Erdos287.FreeLayerLift
