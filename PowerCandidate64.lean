module

public import CompleteThrough63
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow64seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed5 (PrimeFactors.cons pow64seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed7 (PrimeFactors.cons pow64seed17 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed1050167 : IsPrimeNat 1050167 :=
  primeNatOfCompact 1050167 5 21 [2, 13, 13, 13, 239] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed13 (PrimeFactors.cons pow64seed13 (PrimeFactors.cons pow64seed13 (PrimeFactors.cons pow64seed239 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed25204009 : IsPrimeNat 25204009 :=
  primeNatOfCompact 25204009 14 25 [2, 2, 2, 3, 1050167] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed3 (PrimeFactors.cons pow64seed1050167 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow64seed21473815669 : IsPrimeNat 21473815669 :=
  primeNatOfCompact 21473815669 2 35 [2, 2, 3, 71, 25204009] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow64seed3 (PrimeFactors.cons pow64seed71 (PrimeFactors.cons pow64seed25204009 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow64Q : Nat := 21473815669
def pow64Cut : Nat := 4*pow64Q^107
def pow64P : Nat := pow64Cut+1
def pow64U : Nat := 1358*(pow64Cut/500)
theorem pow64Q_prime : pow64Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow64seed21473815669.1, fun d hlo hhi hd => pow64seed21473815669.2 d hd hlo hhi⟩
theorem pow64P_prime : pow64P.Prime := by
  apply prime_of_power_modular_checks pow64P pow64Q 106 2 3676 <;> first | exact pow64Q_prime | decide +kernel
theorem pow64Window : intervalExcluded pow64P pow64U := by
  exact power_family_window_wide pow64Q 106 4 10 pow64U pow64Q_prime pow64P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow64Overlap : pow64P ≤ pow63U+1 := by decide +kernel
theorem pow64Extension : pow63U < pow64U := by decide +kernel
theorem completeThrough64 : intervalExcluded 2 pow64U :=
  intervalExcluded_join _ _ _ _ completeThrough63 pow64Window pow64Overlap
#print axioms completeThrough64
end Erdos287
