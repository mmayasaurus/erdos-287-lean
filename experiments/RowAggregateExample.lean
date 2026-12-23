module
public import RowAggregateDepth
@[expose] public section
namespace Erdos287
/-- Two selected multiples recur at level 5, but the row itself
retains the factor of 5, so no complement avoiding 5 can complete it. -/
theorem row_aggregate_pair_fixture : (5:ℕ)∣(unitSum [5,10]).den := by decide +kernel

theorem row_aggregate_pair_obstruction (B : List ℕ)
    (hpos : ∀ b∈B,0<b) (hn : ∀ b∈B,¬(5:ℕ)∣b) :
    unitSum ([5,10]++B)≠1 := by
  intro hs
  have hp := prime_row_aggregate_loses_level 5 1 [5,10] B (by decide) (by decide) hpos
    (by simpa using hn) hs
  exact hp (by simpa using row_aggregate_pair_fixture)

#print axioms row_aggregate_pair_obstruction
end Erdos287
