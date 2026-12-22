module

public import PowerFamily
public import CompleteThrough59
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def pow60Q : Nat := 18570715301
def pow60Cut : Nat := 6*pow60Q^105
def pow60P : Nat := pow60Cut+1
def pow60U : Nat := 173*(pow60Cut/64)
theorem pow60Q_prime : pow60Q.Prime := by
  apply prime_of_power_modular_checks pow60Q 4318771 0 2 36
  · decide +kernel
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem pow60P_prime : pow60P.Prime := by
  apply prime_of_power_modular_checks pow60P pow60Q 104 2 3586 <;> first | exact pow60Q_prime | decide +kernel
theorem pow60Window : intervalExcluded (pow60Cut+1) pow60U := by
  exact power_family_window pow60Q 104 6 16 pow60U pow60Q_prime pow60P_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pow60Overlap : pow60Cut+1 ≤ cube59U+1 := by decide +kernel
theorem pow60Extension : cube59U < pow60U := by decide +kernel
theorem pow60Complete : intervalExcluded 2 pow60U :=
  intervalExcluded_join _ _ _ _ completeThrough59 pow60Window pow60Overlap
#print axioms pow60Complete
end Erdos287
