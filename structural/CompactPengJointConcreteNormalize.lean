import CompactPengActualJointCombined
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
theorem compact_frozen_presieve_norm (U D : ℕ) :
    ‖frozenPrimeProduct U D‖ ≤ 1 := by
  unfold frozenPrimeProduct
  apply compact_frozen_product_norm
  intro p hp
  unfold preSievePrimes at hp
  rcases Finset.mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primesLE h
  · exact Nat.prime_of_mem_primeFactors h

theorem compact_joint_concrete_normalization {U D y : ℕ} {N : ℝ}
    (hy : 2 ≤ y) (hylog : 80 ≤ Real.log y) (hv : 1 ≤ Real.log N)
    (hyupper : Real.log y ≤ (Real.log N)^(1/3 : ℝ)) :
    0 < preSievedPrimeProduct y (preSieveModulus U D) ∧
    (preSievedPrimeProduct y (preSieveModulus U D))⁻¹ ≤ (2+Real.log N)^4 ∧
    ‖frozenPrimeProduct U D‖ ≤ 1 := by
  obtain ⟨hP,hI⟩ := compact_small_prime_normalization (W:=preSieveModulus U D) hy hylog hv hyupper
  exact ⟨hP,hI,compact_frozen_presieve_norm U D⟩
#print axioms compact_frozen_presieve_norm
#print axioms compact_joint_concrete_normalization
end
end Erdos287.CompactPole
