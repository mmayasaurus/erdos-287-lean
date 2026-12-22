module

public import CompleteThrough76
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow77seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow77seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow77seed7 (PrimeFactors.cons pow77seed17 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow77seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed4621 : IsPrimeNat 4621 :=
  primeNatOfCompact 4621 2 13 [2, 2, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed5 (PrimeFactors.cons pow77seed7 (PrimeFactors.cons pow77seed11 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow77seed24153643531 : IsPrimeNat 24153643531 :=
  primeNatOfCompact 24153643531 2 35 [2, 3, 3, 3, 3, 3, 3, 3, 5, 239, 4621] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed3 (PrimeFactors.cons pow77seed5 (PrimeFactors.cons pow77seed239 (PrimeFactors.cons pow77seed4621 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow77Q : Nat := 24153643531
def pow77Cut : Nat := 6*pow77Q^107
def pow77P : Nat := pow77Cut+1
def pow77U : Nat := 1358*(pow77Cut/500)
theorem pow77Q_prime : pow77Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow77seed24153643531.1, fun d hlo hhi hd => pow77seed24153643531.2 d hd hlo hhi⟩
theorem pow77P_prime : pow77P.Prime := by
  apply prime_of_power_modular_checks pow77P pow77Q 106 2 3695 <;> first | exact pow77Q_prime | decide +kernel
theorem pow77Window : intervalExcluded pow77P pow77U :=
  power_family_window_wide pow77Q 106 6 16 pow77U pow77Q_prime pow77P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow77Overlap : pow77P ≤ pow76U+1 := by decide +kernel
theorem pow77Extension : pow76U < pow77U := by decide +kernel
theorem completeThrough77 : intervalExcluded 2 pow77U :=
  intervalExcluded_join _ _ _ _ completeThrough76 pow77Window pow77Overlap
#print axioms completeThrough77
end Erdos287
