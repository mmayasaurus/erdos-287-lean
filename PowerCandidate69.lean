module

public import CompleteThrough68
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow69seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed3 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed3299 : IsPrimeNat 3299 :=
  primeNatOfCompact 3299 2 12 [2, 17, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed17 (PrimeFactors.cons pow69seed97 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed2549 : IsPrimeNat 2549 :=
  primeNatOfCompact 2549 2 12 [2, 2, 7, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed7 (PrimeFactors.cons pow69seed7 (PrimeFactors.cons pow69seed13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed5099 : IsPrimeNat 5099 :=
  primeNatOfCompact 5099 2 13 [2, 2549] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed2549 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow69seed44577242651 : IsPrimeNat 44577242651 :=
  primeNatOfCompact 44577242651 2 36 [2, 5, 5, 53, 3299, 5099] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow69seed5 (PrimeFactors.cons pow69seed5 (PrimeFactors.cons pow69seed53 (PrimeFactors.cons pow69seed3299 (PrimeFactors.cons pow69seed5099 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow69Q : Nat := 44577242651
def pow69Cut : Nat := 6*pow69Q^104
def pow69P : Nat := pow69Cut+1
def pow69U : Nat := 1358*(pow69Cut/500)
theorem pow69Q_prime : pow69Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow69seed44577242651.1, fun d hlo hhi hd => pow69seed44577242651.2 d hd hlo hhi⟩
theorem pow69P_prime : pow69P.Prime := by
  apply prime_of_power_modular_checks pow69P pow69Q 103 2 3683 <;> first | exact pow69Q_prime | decide +kernel
theorem pow69Window : intervalExcluded pow69P pow69U :=
  power_family_window_wide pow69Q 103 6 16 pow69U pow69Q_prime pow69P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow69Overlap : pow69P ≤ pow68U+1 := by decide +kernel
theorem pow69Extension : pow68U < pow69U := by decide +kernel
theorem completeThrough69 : intervalExcluded 2 pow69U :=
  intervalExcluded_join _ _ _ _ completeThrough68 pow69Window pow69Overlap
#print axioms completeThrough69
end Erdos287
