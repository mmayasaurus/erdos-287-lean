module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyninthP : Nat := 42856663044612390*2^3498+1
def thirtyninthQ : Nat := 2*thirtyninthP - 1
def thirtyninthCut : Nat := thirtyninthQ
def thirtyninthU : Nat := 173*(thirtyninthCut/64)

theorem thirtyninthP_prime : thirtyninthP.Prime := by
  apply prime_of_two_power_modular_checks thirtyninthP 3497 11 3556 <;> decide +kernel
theorem thirtyninthQ_prime : thirtyninthQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyninthQ 3497 7 3556 <;> decide +kernel
theorem thirtyninthWindow : intervalExcluded (thirtyninthCut+1) thirtyninthU := by
  simpa [thirtyninthCut,thirtyninthU,thirtyninthQ,show 2*thirtyninthP-1+1 = 2*thirtyninthP by decide +kernel]
    using reflectedPrimePair thirtyninthP thirtyninthP_prime thirtyninthQ_prime (by decide +kernel)

#print axioms thirtyninthWindow
end Erdos287
