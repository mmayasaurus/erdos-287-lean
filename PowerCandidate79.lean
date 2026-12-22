module

public import CompleteThrough78
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow79seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed3 (PrimeFactors.cons pow79seed5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed3 (PrimeFactors.cons pow79seed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed11 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed89 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed196543 : IsPrimeNat 196543 :=
  primeNatOfCompact 196543 3 18 [2, 3, 3, 61, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed3 (PrimeFactors.cons pow79seed3 (PrimeFactors.cons pow79seed61 (PrimeFactors.cons pow79seed179 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed2437133201 : IsPrimeNat 2437133201 :=
  primeNatOfCompact 2437133201 6 32 [2, 2, 2, 2, 5, 5, 31, 196543] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed5 (PrimeFactors.cons pow79seed5 (PrimeFactors.cons pow79seed31 (PrimeFactors.cons pow79seed196543 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow79seed102359594443 : IsPrimeNat 102359594443 :=
  primeNatOfCompact 102359594443 2 37 [2, 3, 7, 2437133201] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow79seed3 (PrimeFactors.cons pow79seed7 (PrimeFactors.cons pow79seed2437133201 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow79Q : Nat := 102359594443
def pow79Cut : Nat := 4*pow79Q^101
def pow79P : Nat := pow79Cut+1
def pow79U : Nat := 1358*(pow79Cut/500)
theorem pow79Q_prime : pow79Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow79seed102359594443.1, fun d hlo hhi hd => pow79seed102359594443.2 d hd hlo hhi⟩
theorem pow79P_prime : pow79P.Prime := by
  apply prime_of_power_modular_checks pow79P pow79Q 100 2 3698 <;> first | exact pow79Q_prime | decide +kernel
theorem pow79Window : intervalExcluded pow79P pow79U :=
  power_family_window_wide pow79Q 100 4 10 pow79U pow79Q_prime pow79P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow79Overlap : pow79P ≤ pow78U+1 := by decide +kernel
theorem pow79Extension : pow78U < pow79U := by decide +kernel
theorem completeThrough79 : intervalExcluded 2 pow79U :=
  intervalExcluded_join _ _ _ _ completeThrough78 pow79Window pow79Overlap
#print axioms completeThrough79
end Erdos287
