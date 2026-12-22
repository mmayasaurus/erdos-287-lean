module

public import CompleteThrough69
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow70seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed5 (PrimeFactors.cons pow70seed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed30661 : IsPrimeNat 30661 :=
  primeNatOfCompact 30661 2 15 [2, 2, 3, 5, 7, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed5 (PrimeFactors.cons pow70seed7 (PrimeFactors.cons pow70seed73 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed355974211 : IsPrimeNat 355974211 :=
  primeNatOfCompact 355974211 2 29 [2, 3, 3, 3, 5, 43, 30661] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed3 (PrimeFactors.cons pow70seed5 (PrimeFactors.cons pow70seed43 (PrimeFactors.cons pow70seed30661 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow70seed93265243283 : IsPrimeNat 93265243283 :=
  primeNatOfCompact 93265243283 2 37 [2, 131, 355974211] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow70seed131 (PrimeFactors.cons pow70seed355974211 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow70Q : Nat := 93265243283
def pow70Cut : Nat := 6*pow70Q^101
def pow70P : Nat := pow70Cut+1
def pow70U : Nat := 1358*(pow70Cut/500)
theorem pow70Q_prime : pow70Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow70seed93265243283.1, fun d hlo hhi hd => pow70seed93265243283.2 d hd hlo hhi⟩
theorem pow70P_prime : pow70P.Prime := by
  apply prime_of_power_modular_checks pow70P pow70Q 100 2 3685 <;> first | exact pow70Q_prime | decide +kernel
theorem pow70Window : intervalExcluded pow70P pow70U :=
  power_family_window_wide pow70Q 100 6 16 pow70U pow70Q_prime pow70P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow70Overlap : pow70P ≤ pow69U+1 := by decide +kernel
theorem pow70Extension : pow69U < pow70U := by decide +kernel
theorem completeThrough70 : intervalExcluded 2 pow70U :=
  intervalExcluded_join _ _ _ _ completeThrough69 pow70Window pow70Overlap
#print axioms completeThrough70
end Erdos287
