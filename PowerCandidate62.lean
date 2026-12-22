module

public import CompleteThrough61
public import PowerFamilyWide
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def pow62Q : Nat := 2060561
def pow62Cut : Nat := 2*pow62Q^175
def pow62P : Nat := pow62Cut+1
def pow62U : Nat := 1358*(pow62Cut/500)
theorem pow62Q_prime : pow62Q.Prime := by norm_num [pow62Q]
theorem pow62P_prime : pow62P.Prime := by
  apply prime_of_power_modular_checks pow62P pow62Q 174 2 3680 <;> first | exact pow62Q_prime | decide +kernel
theorem pow62Window : intervalExcluded pow62P pow62U := by
  exact power_family_window_wide pow62Q 174 2 5 pow62U pow62Q_prime pow62P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow62Overlap : pow62P ≤ ext64U+1 := by decide +kernel
theorem pow62Extension : ext64U < pow62U := by decide +kernel
theorem completeThrough62 : intervalExcluded 2 pow62U :=
  intervalExcluded_join _ _ _ _ completeThrough61 pow62Window pow62Overlap
#print axioms completeThrough62
end Erdos287
