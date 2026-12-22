module

public import CompleteThrough64
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow65seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow65seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow65seed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed82241 : IsPrimeNat 82241 :=
  primeNatOfCompact 82241 3 17 [2, 2, 2, 2, 2, 2, 5, 257] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow65seed5 (PrimeFactors.cons pow65seed257 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed657929 : IsPrimeNat 657929 :=
  primeNatOfCompact 657929 3 20 [2, 2, 2, 82241] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow65seed82241 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow65seed376335389 : IsPrimeNat 376335389 :=
  primeNatOfCompact 376335389 2 29 [2, 2, 11, 13, 657929] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow65seed11 (PrimeFactors.cons pow65seed13 (PrimeFactors.cons pow65seed657929 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow65Q : Nat := 376335389
def pow65Cut : Nat := 2*pow65Q^129
def pow65P : Nat := pow65Cut+1
def pow65U : Nat := 1358*(pow65Cut/500)
theorem pow65Q_prime : pow65Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow65seed376335389.1, fun d hlo hhi hd => pow65seed376335389.2 d hd hlo hhi⟩
theorem pow65P_prime : pow65P.Prime := by
  apply prime_of_power_modular_checks pow65P pow65Q 128 2 3677 <;> first | exact pow65Q_prime | decide +kernel
theorem pow65Window : intervalExcluded pow65P pow65U := by
  exact power_family_window_wide pow65Q 128 2 5 pow65U pow65Q_prime pow65P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow65Overlap : pow65P ≤ pow64U+1 := by decide +kernel
theorem pow65Extension : pow64U < pow65U := by decide +kernel
theorem completeThrough65 : intervalExcluded 2 pow65U :=
  intervalExcluded_join _ _ _ _ completeThrough64 pow65Window pow65Overlap
#print axioms completeThrough65
end Erdos287
