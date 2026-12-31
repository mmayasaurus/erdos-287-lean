import CompactDemandGridCountBits
import CompactDemandGridWideFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 20000000

theorem narrow_grid_counts_17 :
    ∀ j<94236,∃ U⊆narrowGridSites.toFinset,U.card=17 ∧ gridNumerator 720720 U=149072+j := by
  apply packed_grid_count_interval 720720 400000 149072 94236 17 narrowGridSites
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel

theorem narrow_grid_counts_18 :
    ∀ j<94236,∃ U⊆narrowGridSites.toFinset,U.card=18 ∧ gridNumerator 720720 U=149072+j := by
  apply packed_grid_count_interval 720720 400000 149072 94236 18 narrowGridSites
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel

#print axioms narrow_grid_counts_17
#print axioms narrow_grid_counts_18
end Erdos287
