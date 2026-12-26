import MixedParityRepairActual
open scoped BigOperators
namespace Erdos287
/-- In [20,100], omit just 22 and 64 and retain their odd neighbors.
The exact dyadic layer exponent is six; this mask preserves all
other even sites and clears the entire 2-adic denominator. -/
theorem mixed_parity_20_100 :
    gapSafe (repairedParityMask 20 100 {22,64}) 20 100 ∧
    2^Nat.log 2 100∣∑ n∈repairedParityMask 20 100 {22,64},Nat.lcmUpto 100/n ∧
    (repairedParityMask 20 100 {22,64}).card=43 ∧
    ({21,23,63,65}:Finset ℕ)⊆repairedParityMask 20 100 {22,64} := by
  refine ⟨repaired_parity_mask_gap 20 100 {22,64} (by decide) (by decide +kernel),?_⟩
  decide +kernel
#print axioms mixed_parity_20_100
end Erdos287
