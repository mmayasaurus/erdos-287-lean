module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirdP : Nat := 54732668190*2^3466+1
def thirdQ : Nat := 2*thirdP - 1
def thirdCut : Nat := thirdQ
def thirdU : Nat := 173*(thirdCut/64)

theorem thirdP_prime : thirdP.Prime := by
  apply prime_of_two_power_modular_checks thirdP 3465 11 3510 <;> decide +kernel
theorem thirdQ_prime : thirdQ.Prime := by
  apply prime_of_two_power_modular_checks thirdQ 3465 7 3510 <;> decide +kernel
theorem thirdWindow : intervalExcluded (thirdCut+1) thirdU := by
  simpa [thirdCut,thirdU,thirdQ,show 2*thirdP-1+1 = 2*thirdP by decide +kernel]
    using reflectedPrimePair thirdP thirdP_prime thirdQ_prime (by decide +kernel)

#print axioms thirdWindow
end Erdos287
