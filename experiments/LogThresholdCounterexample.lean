module
public import SaturationCertificate
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000
theorem modulus22273_prime : ∀ r, r ∣ 22273 → 1 < r → r < 22273 → False := by
  have hp : IsPrimeNat 22273 := by
    have h3 : IsPrimeNat 3 := primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h29 : IsPrimeNat 29 := by
      have h7 : IsPrimeNat 7 := primeNatOfCompact 7 3 3 [2,3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons h3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact primeNatOfCompact 29 2 5 [2,2,7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons h7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact primeNatOfCompact 22273 5 15 [2,2,2,2,2,2,2,2,3,29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons h3 (PrimeFactors.cons h29 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact hp.2
-- The exact cofactor weights are used, so no floating-point or sampled residues.
theorem optional_log_bound_failure :
    bitReach 22273 ((List.range' 1 20).map (fun k => 232792560/k)) ≠ 2^22273-1 := by decide +kernel
theorem optional_full_at22 :
    bitReach 22273 ((List.range' 1 22).map (fun k => 232792560/k)) = 2^22273-1 := by decide +kernel
#print axioms optional_log_bound_failure
#print axioms optional_full_at22
end Erdos287
