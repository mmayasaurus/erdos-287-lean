import CompactAllFiniteLogstep
namespace Erdos287.FreeLayerLift
set_option maxRecDepth 100000
theorem binary_phase_example_1000:
    10^276*(201*(Nat.log 2 997+2))^167 < (100*997)^167 := by decide +kernel
#print axioms binary_phase_example_1000
end Erdos287.FreeLayerLift
