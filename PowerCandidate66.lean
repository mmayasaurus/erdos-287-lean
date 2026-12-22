module

public import CompleteThrough65
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow66seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed3 (PrimeFactors.cons pow66seed3 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed3 (PrimeFactors.cons pow66seed3 (PrimeFactors.cons pow66seed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed9316231 : IsPrimeNat 9316231 :=
  primeNatOfCompact 9316231 3 24 [2, 3, 5, 7, 11, 37, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed3 (PrimeFactors.cons pow66seed5 (PrimeFactors.cons pow66seed7 (PrimeFactors.cons pow66seed11 (PrimeFactors.cons pow66seed37 (PrimeFactors.cons pow66seed109 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow66seed34432789777 : IsPrimeNat 34432789777 :=
  primeNatOfCompact 34432789777 5 36 [2, 2, 2, 2, 3, 7, 11, 9316231] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow66seed3 (PrimeFactors.cons pow66seed7 (PrimeFactors.cons pow66seed11 (PrimeFactors.cons pow66seed9316231 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow66Q : Nat := 34432789777
def pow66Cut : Nat := 4*pow66Q^105
def pow66P : Nat := pow66Cut+1
def pow66U : Nat := 1358*(pow66Cut/500)
theorem pow66Q_prime : pow66Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow66seed34432789777.1, fun d hlo hhi hd => pow66seed34432789777.2 d hd hlo hhi⟩
theorem pow66P_prime : pow66P.Prime := by
  apply prime_of_power_modular_checks pow66P pow66Q 104 2 3679 <;> first | exact pow66Q_prime | decide +kernel
theorem pow66Window : intervalExcluded pow66P pow66U :=
  power_family_window_wide pow66Q 104 4 10 pow66U pow66Q_prime pow66P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow66Overlap : pow66P ≤ pow65U+1 := by decide +kernel
theorem pow66Extension : pow65U < pow66U := by decide +kernel
theorem completeThrough66 : intervalExcluded 2 pow66U :=
  intervalExcluded_join _ _ _ _ completeThrough65 pow66Window pow66Overlap
#print axioms completeThrough66
end Erdos287
