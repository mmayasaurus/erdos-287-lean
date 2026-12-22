module

public import CompleteThrough77
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow78seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed11 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2, 2, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed11 (PrimeFactors.cons pow78seed23 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed12157 : IsPrimeNat 12157 :=
  primeNatOfCompact 12157 2 14 [2, 2, 3, 1013] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed3 (PrimeFactors.cons pow78seed1013 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed4935743 : IsPrimeNat 4935743 :=
  primeNatOfCompact 4935743 5 23 [2, 7, 29, 12157] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed7 (PrimeFactors.cons pow78seed29 (PrimeFactors.cons pow78seed12157 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow78seed355373497 : IsPrimeNat 355373497 :=
  primeNatOfCompact 355373497 7 29 [2, 2, 2, 3, 3, 4935743] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow78seed3 (PrimeFactors.cons pow78seed3 (PrimeFactors.cons pow78seed4935743 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow78Q : Nat := 355373497
def pow78Cut : Nat := 4*pow78Q^130
def pow78P : Nat := pow78Cut+1
def pow78U : Nat := 1358*(pow78Cut/500)
theorem pow78Q_prime : pow78Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow78seed355373497.1, fun d hlo hhi hd => pow78seed355373497.2 d hd hlo hhi⟩
theorem pow78P_prime : pow78P.Prime := by
  apply prime_of_power_modular_checks pow78P pow78Q 129 2 3696 <;> first | exact pow78Q_prime | decide +kernel
theorem pow78Window : intervalExcluded pow78P pow78U :=
  power_family_window_wide pow78Q 129 4 10 pow78U pow78Q_prime pow78P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow78Overlap : pow78P ≤ pow77U+1 := by decide +kernel
theorem pow78Extension : pow77U < pow78U := by decide +kernel
theorem completeThrough78 : intervalExcluded 2 pow78U :=
  intervalExcluded_join _ _ _ _ completeThrough77 pow78Window pow78Overlap
#print axioms completeThrough78
end Erdos287
