module

public import CompleteThrough74
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow75seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed5 (PrimeFactors.cons pow75seed5 (PrimeFactors.cons pow75seed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed251 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed3 (PrimeFactors.cons pow75seed3 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed1481 : IsPrimeNat 1481 :=
  primeNatOfCompact 1481 3 11 [2, 2, 2, 5, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed5 (PrimeFactors.cons pow75seed37 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed2963 : IsPrimeNat 2963 :=
  primeNatOfCompact 2963 2 12 [2, 1481] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed1481 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed5927 : IsPrimeNat 5927 :=
  primeNatOfCompact 5927 5 13 [2, 2963] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed2963 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed3485077 : IsPrimeNat 3485077 :=
  primeNatOfCompact 3485077 5 22 [2, 2, 3, 7, 7, 5927] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed3 (PrimeFactors.cons pow75seed7 (PrimeFactors.cons pow75seed7 (PrimeFactors.cons pow75seed5927 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed31553887159 : IsPrimeNat 31553887159 :=
  primeNatOfCompact 31553887159 3 35 [2, 3, 3, 503, 3485077] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed3 (PrimeFactors.cons pow75seed3 (PrimeFactors.cons pow75seed503 (PrimeFactors.cons pow75seed3485077 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow75seed126215548637 : IsPrimeNat 126215548637 :=
  primeNatOfCompact 126215548637 2 37 [2, 2, 31553887159] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow75seed31553887159 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow75Q : Nat := 126215548637
def pow75Cut : Nat := 6*pow75Q^100
def pow75P : Nat := pow75Cut+1
def pow75U : Nat := 1358*(pow75Cut/500)
theorem pow75Q_prime : pow75Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow75seed126215548637.1, fun d hlo hhi hd => pow75seed126215548637.2 d hd hlo hhi⟩
theorem pow75P_prime : pow75P.Prime := by
  apply prime_of_power_modular_checks pow75P pow75Q 99 2 3692 <;> first | exact pow75Q_prime | decide +kernel
theorem pow75Window : intervalExcluded pow75P pow75U :=
  power_family_window_wide pow75Q 99 6 16 pow75U pow75Q_prime pow75P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow75Overlap : pow75P ≤ pow74U+1 := by decide +kernel
theorem pow75Extension : pow74U < pow75U := by decide +kernel
theorem completeThrough75 : intervalExcluded 2 pow75U :=
  intervalExcluded_join _ _ _ _ completeThrough74 pow75Window pow75Overlap
#print axioms completeThrough75
end Erdos287
