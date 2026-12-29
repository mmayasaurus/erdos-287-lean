import CompactDenseFiniteProbe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
theorem denseCheck11:denseFiniteCheck 1421 1549=true:=by decide +kernel
#print axioms denseCheck11
end Erdos287.FreeLayerLift
