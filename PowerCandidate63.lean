module

public import CompleteThrough62
public import PowerFamilyWide
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def pow63Q : Nat := 68252906903
def pow63Cut : Nat := 4*pow63Q^102
def pow63P : Nat := pow63Cut+1
def pow63U : Nat := 1358*(pow63Cut/500)
theorem pow63Q_prime : pow63Q.Prime := by
  apply prime_of_power_modular_checks pow63Q 1480733 0 2 37
  · decide +kernel
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem pow63P_prime : pow63P.Prime := by
  apply prime_of_power_modular_checks pow63P pow63Q 101 2 3680 <;> first | exact pow63Q_prime | decide +kernel
theorem pow63Window : intervalExcluded pow63P pow63U := by
  exact power_family_window_wide pow63Q 101 4 10 pow63U pow63Q_prime pow63P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow63Overlap : pow63P ≤ pow62U+1 := by decide +kernel
theorem pow63Extension : pow62U < pow63U := by decide +kernel
theorem completeThrough63 : intervalExcluded 2 pow63U :=
  intervalExcluded_join _ _ _ _ completeThrough62 pow63Window pow63Overlap
#print axioms completeThrough63
end Erdos287
