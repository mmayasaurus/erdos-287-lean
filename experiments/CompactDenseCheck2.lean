import CompactDenseFiniteProbe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
theorem denseCheck2:denseFiniteCheck 269 397=true:=by decide +kernel
#print axioms denseCheck2
end Erdos287.FreeLayerLift
