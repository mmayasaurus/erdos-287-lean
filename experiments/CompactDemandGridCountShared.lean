import CompactDemandGridCountTransfer
import CompactDemandGridCountFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 20000000

theorem narrow_grid_shared_counts :
    ∀ k∈Finset.Icc 17 25,∀ j<2012,∃ U⊆narrowGridSites.toFinset,
      U.card=k ∧ gridNumerator 720720 U=241296+j := by
  intro k hk
  apply packed_grid_count_interval 720720 400000 241296 2012 k narrowGridSites
  · decide +kernel
  · decide +kernel
  · decide
  · have hk':k=17∨k=18∨k=19∨k=20∨k=21∨k=22∨k=23∨k=24∨k=25:=by
      simp only [Finset.mem_Icc] at hk
      omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms narrow_grid_shared_counts
end Erdos287
