module

public import CompleteThrough66
public import PowerFamilyWide
public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem pow67seed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed11 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed3 (PrimeFactors.cons pow67seed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2, 2, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed73 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed8086801 : IsPrimeNat 8086801 :=
  primeNatOfCompact 8086801 11 23 [2, 2, 2, 2, 3, 5, 5, 23, 293] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed3 (PrimeFactors.cons pow67seed5 (PrimeFactors.cons pow67seed5 (PrimeFactors.cons pow67seed23 (PrimeFactors.cons pow67seed293 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed339645643 : IsPrimeNat 339645643 :=
  primeNatOfCompact 339645643 2 29 [2, 3, 7, 8086801] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed3 (PrimeFactors.cons pow67seed7 (PrimeFactors.cons pow67seed8086801 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pow67seed14265117007 : IsPrimeNat 14265117007 :=
  primeNatOfCompact 14265117007 3 34 [2, 3, 7, 339645643] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons pow67seed3 (PrimeFactors.cons pow67seed7 (PrimeFactors.cons pow67seed339645643 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pow67Q : Nat := 14265117007
def pow67Cut : Nat := 4*pow67Q^109
def pow67P : Nat := pow67Cut+1
def pow67U : Nat := 1358*(pow67Cut/500)
theorem pow67Q_prime : pow67Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨pow67seed14265117007.1, fun d hlo hhi hd => pow67seed14265117007.2 d hd hlo hhi⟩
theorem pow67P_prime : pow67P.Prime := by
  apply prime_of_power_modular_checks pow67P pow67Q 108 2 3680 <;> first | exact pow67Q_prime | decide +kernel
theorem pow67Window : intervalExcluded pow67P pow67U :=
  power_family_window_wide pow67Q 108 4 10 pow67U pow67Q_prime pow67P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow67Overlap : pow67P ≤ pow66U+1 := by decide +kernel
theorem pow67Extension : pow66U < pow67U := by decide +kernel
theorem completeThrough67 : intervalExcluded 2 pow67U :=
  intervalExcluded_join _ _ _ _ completeThrough66 pow67Window pow67Overlap
#print axioms completeThrough67
end Erdos287
