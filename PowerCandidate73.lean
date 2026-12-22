module

public import CompleteThrough72
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow73seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed3 (PrimeFactors.cons pow73seed5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed29 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed3 (PrimeFactors.cons pow73seed5 (PrimeFactors.cons pow73seed5 (PrimeFactors.cons pow73seed7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed496073 : IsPrimeNat 496073 :=
  primeNatOfCompact 496073 3 19 [2, 2, 2, 59, 1051] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed59 (PrimeFactors.cons pow73seed1051 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed30756527 : IsPrimeNat 30756527 :=
  primeNatOfCompact 30756527 5 25 [2, 31, 496073] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed31 (PrimeFactors.cons pow73seed496073 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow73seed12179584693 : IsPrimeNat 12179584693 :=
  primeNatOfCompact 12179584693 2 34 [2, 2, 3, 3, 11, 30756527] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow73seed3 (PrimeFactors.cons pow73seed3 (PrimeFactors.cons pow73seed11 (PrimeFactors.cons pow73seed30756527 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow73Q : Nat := 12179584693
def pow73Cut : Nat := 4*pow73Q^110
def pow73P : Nat := pow73Cut+1
def pow73U : Nat := 1358*(pow73Cut/500)
theorem pow73Q_prime : pow73Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow73seed12179584693.1, fun d hlo hhi hd => pow73seed12179584693.2 d hd hlo hhi⟩
theorem pow73P_prime : pow73P.Prime := by
  apply prime_of_power_modular_checks pow73P pow73Q 109 2 3689 <;> first | exact pow73Q_prime | decide +kernel
theorem pow73Window : intervalExcluded pow73P pow73U :=
  power_family_window_wide pow73Q 109 4 10 pow73U pow73Q_prime pow73P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow73Overlap : pow73P ≤ pow72U+1 := by decide +kernel
theorem pow73Extension : pow72U < pow73U := by decide +kernel
theorem completeThrough73 : intervalExcluded 2 pow73U :=
  intervalExcluded_join _ _ _ _ completeThrough72 pow73Window pow73Overlap
#print axioms completeThrough73
end Erdos287
