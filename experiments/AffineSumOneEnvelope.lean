import ActualSumOneAffineCut
open scoped BigOperators
namespace Erdos287
/-- Separate gap-aware envelopes accept the target and the target
    denominator divides the joint grid. The affine cut uses more. -/
theorem sum_one_affine_envelope_pass :
    (30:ℕ)∣Nat.lcm 90 56 ∧
    (420:ℕ)≤504 ∧ 504≤1113 ∧ 315≤360 ∧ 360≤1008 ∧
    420+315≤1428 ∧ 1428≤1204+1305 := by decide

/-- Both separate local guesses are genuine subset masses; their
    simultaneous equality to the target is not assumed. -/
theorem sum_one_affine_local_values :
    (∑ n∈({5}:Finset ℕ),(1:ℚ)/n)*2520=504 ∧
    (∑ n∈({7}:Finset ℕ),(1:ℚ)/n)*2520=360 := by norm_num
#print axioms sum_one_affine_envelope_pass
#print axioms sum_one_affine_local_values
end Erdos287
