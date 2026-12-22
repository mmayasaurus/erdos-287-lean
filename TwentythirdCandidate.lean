module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentythirdP : Nat := 337600279500*2^3492+1
def twentythirdQ : Nat := 2*twentythirdP - 1
def twentythirdCut : Nat := twentythirdQ
def twentythirdU : Nat := 173*(twentythirdCut/64)

theorem twentythirdP_prime : twentythirdP.Prime := by
  apply prime_of_two_power_modular_checks twentythirdP 3491 29 3533 <;> decide +kernel
theorem twentythirdQ_prime : twentythirdQ.Prime := by
  apply prime_of_two_power_modular_checks twentythirdQ 3491 7 3533 <;> decide +kernel
theorem twentythirdWindow : intervalExcluded (twentythirdCut+1) twentythirdU := by
  simpa [twentythirdCut,twentythirdU,twentythirdQ,show 2*twentythirdP-1+1 = 2*twentythirdP by decide +kernel]
    using reflectedPrimePair twentythirdP twentythirdP_prime twentythirdQ_prime (by decide +kernel)

#print axioms twentythirdWindow
end Erdos287
