module

public import CompleteThrough73
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow74seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed53 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed11 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed23 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2, 3, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed3 (PrimeFactors.cons pow74seed47 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed5 (PrimeFactors.cons pow74seed5 (PrimeFactors.cons pow74seed29 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed2903 : IsPrimeNat 2903 :=
  primeNatOfCompact 2903 5 12 [2, 1451] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed1451 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed1643099 : IsPrimeNat 1643099 :=
  primeNatOfCompact 1643099 2 21 [2, 283, 2903] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed283 (PrimeFactors.cons pow74seed2903 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow74seed1054869559 : IsPrimeNat 1054869559 :=
  primeNatOfCompact 1054869559 6 30 [2, 3, 107, 1643099] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow74seed3 (PrimeFactors.cons pow74seed107 (PrimeFactors.cons pow74seed1643099 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow74Q : Nat := 1054869559
def pow74Cut : Nat := 4*pow74Q^123
def pow74P : Nat := pow74Cut+1
def pow74U : Nat := 1358*(pow74Cut/500)
theorem pow74Q_prime : pow74Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow74seed1054869559.1, fun d hlo hhi hd => pow74seed1054869559.2 d hd hlo hhi⟩
theorem pow74P_prime : pow74P.Prime := by
  apply prime_of_power_modular_checks pow74P pow74Q 122 2 3690 <;> first | exact pow74Q_prime | decide +kernel
theorem pow74Window : intervalExcluded pow74P pow74U :=
  power_family_window_wide pow74Q 122 4 10 pow74U pow74Q_prime pow74P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow74Overlap : pow74P ≤ pow73U+1 := by decide +kernel
theorem pow74Extension : pow73U < pow74U := by decide +kernel
theorem completeThrough74 : intervalExcluded 2 pow74U :=
  intervalExcluded_join _ _ _ _ completeThrough73 pow74Window pow74Overlap
#print axioms completeThrough74
end Erdos287
