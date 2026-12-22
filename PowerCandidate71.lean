module

public import CompleteThrough70
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow71seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2, 3, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed7 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed1091 : IsPrimeNat 1091 :=
  primeNatOfCompact 1091 2 11 [2, 5, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed5 (PrimeFactors.cons pow71seed109 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed5 (PrimeFactors.cons pow71seed5 (PrimeFactors.cons pow71seed7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed208099 : IsPrimeNat 208099 :=
  primeNatOfCompact 208099 2 18 [2, 3, 3, 11, 1051] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed3 (PrimeFactors.cons pow71seed11 (PrimeFactors.cons pow71seed1051 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow71seed57667146287 : IsPrimeNat 57667146287 :=
  primeNatOfCompact 57667146287 5 36 [2, 127, 1091, 208099] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow71seed127 (PrimeFactors.cons pow71seed1091 (PrimeFactors.cons pow71seed208099 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow71Q : Nat := 57667146287
def pow71Cut : Nat := 6*pow71Q^103
def pow71P : Nat := pow71Cut+1
def pow71U : Nat := 1358*(pow71Cut/500)
theorem pow71Q_prime : pow71Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow71seed57667146287.1, fun d hlo hhi hd => pow71seed57667146287.2 d hd hlo hhi⟩
theorem pow71P_prime : pow71P.Prime := by
  apply prime_of_power_modular_checks pow71P pow71Q 102 2 3686 <;> first | exact pow71Q_prime | decide +kernel
theorem pow71Window : intervalExcluded pow71P pow71U :=
  power_family_window_wide pow71Q 102 6 16 pow71U pow71Q_prime pow71P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow71Overlap : pow71P ≤ pow70U+1 := by decide +kernel
theorem pow71Extension : pow70U < pow71U := by decide +kernel
theorem completeThrough71 : intervalExcluded 2 pow71U :=
  intervalExcluded_join _ _ _ _ completeThrough70 pow71Window pow71Overlap
#print axioms completeThrough71
end Erdos287
