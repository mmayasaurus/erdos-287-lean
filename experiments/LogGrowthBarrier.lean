module
public import RequestBitsetIff
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
private theorem growthPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons growthPrime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons growthPrime3 ((PrimeFactors.cons growthPrime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons growthPrime3 ((PrimeFactors.cons growthPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons growthPrime5 ((PrimeFactors.cons growthPrime19 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem growthPrime49279 : IsPrimeNat 49279 :=
  primeNatOfCompact 49279 3 16 [2, 3, 43, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons growthPrime3 ((PrimeFactors.cons growthPrime43 ((PrimeFactors.cons growthPrime191 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem modulus49279_prime : IsPrimeNat 49279 := growthPrime49279
theorem saturation49279_not24 :
    bitReach 49279 ((List.range' 1 24).map (fun k => 26771144400/k)) ≠ 2^49279-1 := by decide +kernel
theorem saturation49279_at25 :
    bitReach 49279 ((List.range' 1 25).map (fun k => 26771144400/k)) = 2^49279-1 := by decide +kernel
theorem saturation49279_missing98 :
    (requestBits 49279 26771144400 [] (List.range' 1 24)).testBit 98 = false := by decide +kernel
theorem no_optional24_sum98 :
    ¬ ∃ ks : List Nat, ks.Sublist (List.range' 1 24) ∧
      (ks.map (fun c => 26771144400/c)).sum % 49279 = 98 := by
  intro h
  obtain ⟨ks,hs,he⟩ := h
  have hb := requestBits_complete 49279 26771144400 (by decide) [] _ ks (by decide +kernel) hs (by simp)
  rw [he,saturation49279_missing98] at hb
  contradiction
#print axioms no_optional24_sum98
#print axioms saturation49279_not24
#print axioms saturation49279_at25
end Erdos287
