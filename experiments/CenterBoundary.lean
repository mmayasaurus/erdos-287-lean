module
public import RequestEnumerate
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem rank4_center_forbidden :
    (requestSums 1373 26771144400 [9,12,19,25,23,17,21] (List.range' 9 18)).contains 0 = false := by decide +kernel
theorem rank5_center_forbidden :
    (requestSums 1373 26771144400 [9,19,25,23,17,26,21] (List.range' 9 18)).contains 0 = false := by decide +kernel
/-- Adding just one cofactor to either side destroys the central obstruction.
The witnesses certify only the central row's feasibility, not the conjecture. -/
theorem left_extension_witness :
    let ks : List Nat := [8,9,10,11,12,13,15,17,19,21,23,25,26]
    (∀ k ∈ ks, 8 ≤ k ∧ k ≤ 26) ∧
    1373 ∣ (ks.map (fun k => 26771144400/k)).sum ∧
    (∀ k ∈ [9,12,19,25,23,17,26,21], k ∈ ks) := by decide +kernel
theorem right_extension_rank4_witness :
    let ks : List Nat := [9,10,11,12,15,17,18,19,20,21,23,25,27]
    (∀ k ∈ ks, 9 ≤ k ∧ k ≤ 27) ∧
    1373 ∣ (ks.map (fun k => 80313433200/k)).sum ∧
    (∀ k ∈ [9,12,19,25,23,17,21], k ∈ ks) := by decide +kernel
theorem right_extension_rank5_witness :
    let ks : List Nat := [9,11,13,15,16,17,18,19,20,21,22,23,25,26,27]
    (∀ k ∈ ks, 9 ≤ k ∧ k ≤ 27) ∧
    1373 ∣ (ks.map (fun k => 80313433200/k)).sum ∧
    (∀ k ∈ [9,19,25,23,17,26,21], k ∈ ks) := by decide +kernel
#print axioms left_extension_witness
#print axioms right_extension_rank4_witness
#print axioms right_extension_rank5_witness
end Erdos287
