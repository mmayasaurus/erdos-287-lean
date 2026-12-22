module

public import AdjacentFamily
public import CompleteThrough56

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def adj57T : Nat := 2652085925957559
def adj57P : Nat := 60*adj57T*2^3517+1
def adj57Q : Nat := 61*adj57T*2^3517+1
def adj57Cut : Nat := 60*adj57Q
def adj57U : Nat := 173*(adj57Cut/64)
theorem adj57P_prime : adj57P.Prime := by
  apply prime_of_two_power_modular_checks adj57P 3516 11 3576 <;> decide +kernel
theorem adj57Q_prime : adj57Q.Prime := by
  apply prime_of_two_power_modular_checks adj57Q 3516 11 3576 <;> decide +kernel
theorem adj57Window : intervalExcluded (adj57Cut+1) adj57U := by
  simpa [adj57Cut,adj57U] using
    (adjacent_family_window adj57P adj57Q 60 162 164 adj57U
      adj57P_prime adj57Q_prime (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem adj57Overlap : adj57Cut+1 ≤ fiftysixthU+1 := by decide +kernel
theorem adj57Extension : fiftysixthU < adj57U := by decide +kernel
theorem adj57Complete : intervalExcluded 2 adj57U :=
  intervalExcluded_join _ _ _ _ completeThrough56 adj57Window adj57Overlap
#print axioms adj57Complete
end Erdos287
