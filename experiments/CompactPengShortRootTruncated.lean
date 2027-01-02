import CompactPengWeightedRootError
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- A concrete range of unit-bounded weights fits the short-root
rounding budget without any counting assumption. -/
theorem compact_truncated_root_payment (N:ℝ) (c S M:ℕ→ℝ)
    (hN:1≤N)
    (hc:∀ q∈Icc 1 ⌊N^(1/250:ℝ)⌋₊,|c q|≤1)
    (he:∀ q∈Icc 1 ⌊N^(1/250:ℝ)⌋₊,|S q-M q|≤N^(976/1000:ℝ)):
    |(∑ q∈Icc 1 ⌊N^(1/250:ℝ)⌋₊,c q*S q)-
      (∑ q∈Icc 1 ⌊N^(1/250:ℝ)⌋₊,c q*M q)|≤N^(98/100:ℝ):=by
  apply compact_weighted_short_root_error _ _ _ _ N hN he
  calc
    _≤∑ q∈Icc 1 ⌊N^(1/250:ℝ)⌋₊,(1:ℝ):=sum_le_sum hc
    _=(⌊N^(1/250:ℝ)⌋₊:ℝ):=by simp [Nat.card_Icc]
    _≤_:=Nat.floor_le (by positivity)
#print axioms compact_truncated_root_payment
end
end Erdos287.CompactPole
