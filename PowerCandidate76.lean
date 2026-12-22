module

public import CompleteThrough75
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow76seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed463 : IsPrimeNat 463 :=
  primeNatOfCompact 463 3 9 [2, 3, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed3 (PrimeFactors.cons pow76seed7 (PrimeFactors.cons pow76seed11 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed11 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed23 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed3 (PrimeFactors.cons pow76seed3 (PrimeFactors.cons pow76seed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed102461 : IsPrimeNat 102461 :=
  primeNatOfCompact 102461 2 17 [2, 2, 5, 47, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed5 (PrimeFactors.cons pow76seed47 (PrimeFactors.cons pow76seed109 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed204923 : IsPrimeNat 204923 :=
  primeNatOfCompact 204923 2 18 [2, 102461] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed102461 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow76seed60533024663 : IsPrimeNat 60533024663 :=
  primeNatOfCompact 60533024663 5 36 [2, 11, 29, 463, 204923] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow76seed11 (PrimeFactors.cons pow76seed29 (PrimeFactors.cons pow76seed463 (PrimeFactors.cons pow76seed204923 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow76Q : Nat := 60533024663
def pow76Cut : Nat := 6*pow76Q^103
def pow76P : Nat := pow76Cut+1
def pow76U : Nat := 1358*(pow76Cut/500)
theorem pow76Q_prime : pow76Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow76seed60533024663.1, fun d hlo hhi hd => pow76seed60533024663.2 d hd hlo hhi⟩
theorem pow76P_prime : pow76P.Prime := by
  apply prime_of_power_modular_checks pow76P pow76Q 102 2 3693 <;> first | exact pow76Q_prime | decide +kernel
theorem pow76Window : intervalExcluded pow76P pow76U :=
  power_family_window_wide pow76Q 102 6 16 pow76U pow76Q_prime pow76P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow76Overlap : pow76P ≤ pow75U+1 := by decide +kernel
theorem pow76Extension : pow75U < pow76U := by decide +kernel
theorem completeThrough76 : intervalExcluded 2 pow76U :=
  intervalExcluded_join _ _ _ _ completeThrough75 pow76Window pow76Overlap
#print axioms completeThrough76
end Erdos287
