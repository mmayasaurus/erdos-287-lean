module

public import CompleteThrough79
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow80seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed1277 : IsPrimeNat 1277 :=
  primeNatOfCompact 1277 2 11 [2, 2, 11, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed11 (PrimeFactors.cons pow80seed29 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed3 (PrimeFactors.cons pow80seed17 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed982621 : IsPrimeNat 982621 :=
  primeNatOfCompact 982621 7 20 [2, 2, 3, 3, 5, 53, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed3 (PrimeFactors.cons pow80seed3 (PrimeFactors.cons pow80seed5 (PrimeFactors.cons pow80seed53 (PrimeFactors.cons pow80seed103 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow80seed25096140341 : IsPrimeNat 25096140341 :=
  primeNatOfCompact 25096140341 2 35 [2, 2, 5, 1277, 982621] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow80seed5 (PrimeFactors.cons pow80seed1277 (PrimeFactors.cons pow80seed982621 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow80Q : Nat := 25096140341
def pow80Cut : Nat := 2*pow80Q^107
def pow80P : Nat := pow80Cut+1
def pow80U : Nat := 1358*(pow80Cut/500)
theorem pow80Q_prime : pow80Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow80seed25096140341.1, fun d hlo hhi hd => pow80seed25096140341.2 d hd hlo hhi⟩
theorem pow80P_prime : pow80P.Prime := by
  apply prime_of_power_modular_checks pow80P pow80Q 106 2 3699 <;> first | exact pow80Q_prime | decide +kernel
theorem pow80Window : intervalExcluded pow80P pow80U :=
  power_family_window_wide pow80Q 106 2 5 pow80U pow80Q_prime pow80P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow80Overlap : pow80P ≤ pow79U+1 := by decide +kernel
theorem pow80Extension : pow79U < pow80U := by decide +kernel
theorem completeThrough80 : intervalExcluded 2 pow80U :=
  intervalExcluded_join _ _ _ _ completeThrough79 pow80Window pow80Overlap
#print axioms completeThrough80
end Erdos287
