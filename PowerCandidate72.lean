module

public import CompleteThrough71
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow72seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed53 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed14323 : IsPrimeNat 14323 :=
  primeNatOfCompact 14323 5 14 [2, 3, 7, 11, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed7 (PrimeFactors.cons pow72seed11 (PrimeFactors.cons pow72seed31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed171877 : IsPrimeNat 171877 :=
  primeNatOfCompact 171877 6 18 [2, 2, 3, 14323] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed14323 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed1986210613 : IsPrimeNat 1986210613 :=
  primeNatOfCompact 1986210613 2 31 [2, 2, 3, 3, 3, 107, 171877] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed3 (PrimeFactors.cons pow72seed107 (PrimeFactors.cons pow72seed171877 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow72seed7944842453 : IsPrimeNat 7944842453 :=
  primeNatOfCompact 7944842453 2 33 [2, 2, 1986210613] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow72seed1986210613 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow72Q : Nat := 7944842453
def pow72Cut : Nat := 6*pow72Q^112
def pow72P : Nat := pow72Cut+1
def pow72U : Nat := 1358*(pow72Cut/500)
theorem pow72Q_prime : pow72Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow72seed7944842453.1, fun d hlo hhi hd => pow72seed7944842453.2 d hd hlo hhi⟩
theorem pow72P_prime : pow72P.Prime := by
  apply prime_of_power_modular_checks pow72P pow72Q 111 2 3687 <;> first | exact pow72Q_prime | decide +kernel
theorem pow72Window : intervalExcluded pow72P pow72U :=
  power_family_window_wide pow72Q 111 6 16 pow72U pow72Q_prime pow72P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow72Overlap : pow72P ≤ pow71U+1 := by decide +kernel
theorem pow72Extension : pow71U < pow72U := by decide +kernel
theorem completeThrough72 : intervalExcluded 2 pow72U :=
  intervalExcluded_join _ _ _ _ completeThrough71 pow72Window pow72Overlap
#print axioms completeThrough72
end Erdos287
