module

public import CompleteThrough80
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow81seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed547 : IsPrimeNat 547 :=
  primeNatOfCompact 547 2 10 [2, 3, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed3 (PrimeFactors.cons pow81seed7 (PrimeFactors.cons pow81seed13 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed131759 : IsPrimeNat 131759 :=
  primeNatOfCompact 131759 11 18 [2, 11, 53, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed11 (PrimeFactors.cons pow81seed53 (PrimeFactors.cons pow81seed113 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow81seed4756763419 : IsPrimeNat 4756763419 :=
  primeNatOfCompact 4756763419 3 33 [2, 3, 11, 547, 131759] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow81seed3 (PrimeFactors.cons pow81seed11 (PrimeFactors.cons pow81seed547 (PrimeFactors.cons pow81seed131759 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow81Q : Nat := 4756763419
def pow81Cut : Nat := 4*pow81Q^115
def pow81P : Nat := pow81Cut+1
def pow81U : Nat := 1358*(pow81Cut/500)
theorem pow81Q_prime : pow81Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow81seed4756763419.1, fun d hlo hhi hd => pow81seed4756763419.2 d hd hlo hhi⟩
theorem pow81P_prime : pow81P.Prime := by
  apply prime_of_power_modular_checks pow81P pow81Q 114 2 3700 <;> first | exact pow81Q_prime | decide +kernel
theorem pow81Window : intervalExcluded pow81P pow81U :=
  power_family_window_wide pow81Q 114 4 10 pow81U pow81Q_prime pow81P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow81Overlap : pow81P ≤ pow80U+1 := by decide +kernel
theorem pow81Extension : pow80U < pow81U := by decide +kernel
theorem completeThrough81 : intervalExcluded 2 pow81U :=
  intervalExcluded_join _ _ _ _ completeThrough80 pow81Window pow81Overlap
#print axioms completeThrough81
end Erdos287
