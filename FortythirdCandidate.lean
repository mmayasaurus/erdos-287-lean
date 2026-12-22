module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortythirdP : Nat := 1144070726468205096*2^3499+1
def fortythirdQ : Nat := 2*fortythirdP - 1
def fortythirdCut : Nat := fortythirdQ
def fortythirdU : Nat := 173*(fortythirdCut/64)

theorem fortythirdP_prime : fortythirdP.Prime := by
  apply prime_of_two_power_modular_checks fortythirdP 3498 7 3561 <;> decide +kernel
theorem fortythirdQ_prime : fortythirdQ.Prime := by
  apply prime_of_two_power_modular_checks fortythirdQ 3498 5 3561 <;> decide +kernel
theorem fortythirdWindow : intervalExcluded (fortythirdCut+1) fortythirdU := by
  simpa [fortythirdCut,fortythirdU,fortythirdQ,show 2*fortythirdP-1+1 = 2*fortythirdP by decide +kernel]
    using reflectedPrimePair fortythirdP fortythirdP_prime fortythirdQ_prime (by decide +kernel)

#print axioms fortythirdWindow
end Erdos287
