module
public import BlockRationalTransport
@[expose] public section
namespace Erdos287
/-- The reduced-block certificate is strictly stronger than a
raw-denominator cut at a particular block. -/
theorem reduced_cut_example :
    (unitSum [2,3]).den ∣ listLCM [5,6930] ∧
    ¬ (unitSum [2,3]).den ∣
       listLCM ([[5],[6,7,9,10,11]].map (fun s => (unitSum s).den)) := by
  decide +kernel

theorem reduced_cut_example_no_unit :
    unitSum [2,3,5,6,7,9,10,11] ≠ 1 := by
  intro h
  have hh : unitSum (([] : List (List ℕ))++[2,3]::[[5],[6,7,9,10,11]]).flatten=1 := h
  have ht := partition_reduced_transport [] [[5],[6,7,9,10,11]] [2,3] hh
  exact reduced_cut_example.2 ht

#print axioms reduced_cut_example
#print axioms reduced_cut_example_no_unit
end Erdos287

namespace Erdos287
/-- Non-dense illustrative example: all raw exterior tests pass,
but the reduced 2-adic peak is isolated. -/
theorem reduced_partition_strict_example :
    (unitSum [2]).den∣listLCM [30,15] ∧
    (unitSum [6,10]).den∣listLCM [2,15] ∧
    (unitSum [15]).den∣listLCM [2,30] ∧
    ¬ (unitSum [2]).den∣listLCM ([[6,10],[15]].map (fun s => (unitSum s).den)) := by
  decide +kernel

theorem reduced_partition_strict_no_unit :
    unitSum [2,6,10,15] ≠ 1 := by
  intro h
  have hh : unitSum (([] : List (List ℕ))++[2]::[[6,10],[15]]).flatten=1 := h
  exact reduced_partition_strict_example.2.2.2
    (partition_reduced_transport [] [[6,10],[15]] [2] hh)

#print axioms reduced_partition_strict_example
#print axioms reduced_partition_strict_no_unit
end Erdos287
