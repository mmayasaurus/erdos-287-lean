import CompactLCMPeriod
import CompactAllFiniteExplicit
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The fixed finite-target example quantifies only the recurrence
state-count reduction, not the size of an actual least endpoint. -/
theorem period_example_113 :
  let I:=oddFamily 113
  let R₀:=12*(∏ p∈I,(p-1))
  let R₁:=12*(I.lcm (fun p=>p-1))
  I.card=29 ∧ R₁=6392983098902400 ∧ R₀^I.card>10^1352 ∧ R₁^2<10^32 := by
  decide +kernel
#print axioms period_example_113
end Erdos287.FreeLayerLift
