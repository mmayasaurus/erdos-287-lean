import CompactDemandGridBits
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

def narrowGridSites : List ℕ :=
  [33,35,36,39,40,42,44,45,48,52,55,56,60,63,65,66,70,72,77,78,80,84,88,90,91,99,104,105,110,112,117,120,126,130,132]

theorem narrow_grid_span :
    ∀ j<293508,49436+j∈gridSubsetNumerators 720720 narrowGridSites.toFinset := by
  apply grid_bits_interval 720720 49436 293508 narrowGridSites
  · decide +kernel
  · decide +kernel

theorem narrow_grid_divisors :
    ∀ x∈narrowGridSites.toFinset,33≤x ∧ x≤132 ∧ x∣720720 := by
  decide +kernel

#print axioms narrow_grid_span
#print axioms narrow_grid_divisors
end Erdos287
