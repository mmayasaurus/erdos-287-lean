module

public import CompleteThrough67
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow68seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed3 (PrimeFactors.cons pow68seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2, 2, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed43 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2, 2, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed13 (PrimeFactors.cons pow68seed13 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed11946343 : IsPrimeNat 11946343 :=
  primeNatOfCompact 11946343 6 24 [2, 3, 17, 173, 677] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed3 (PrimeFactors.cons pow68seed17 (PrimeFactors.cons pow68seed173 (PrimeFactors.cons pow68seed677 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow68seed5160820177 : IsPrimeNat 5160820177 :=
  primeNatOfCompact 5160820177 10 33 [2, 2, 2, 2, 3, 3, 3, 11946343] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow68seed3 (PrimeFactors.cons pow68seed3 (PrimeFactors.cons pow68seed3 (PrimeFactors.cons pow68seed11946343 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow68Q : Nat := 5160820177
def pow68Cut : Nat := 4*pow68Q^114
def pow68P : Nat := pow68Cut+1
def pow68U : Nat := 1358*(pow68Cut/500)
theorem pow68Q_prime : pow68Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow68seed5160820177.1, fun d hlo hhi hd => pow68seed5160820177.2 d hd hlo hhi⟩
theorem pow68P_prime : pow68P.Prime := by
  apply prime_of_power_modular_checks pow68P pow68Q 113 2 3682 <;> first | exact pow68Q_prime | decide +kernel
theorem pow68Window : intervalExcluded pow68P pow68U :=
  power_family_window_wide pow68Q 113 4 10 pow68U pow68Q_prime pow68P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow68Overlap : pow68P ≤ pow67U+1 := by decide +kernel
theorem pow68Extension : pow67U < pow68U := by decide +kernel
theorem completeThrough68 : intervalExcluded 2 pow68U :=
  intervalExcluded_join _ _ _ _ completeThrough67 pow68Window pow68Overlap
#print axioms completeThrough68
end Erdos287
