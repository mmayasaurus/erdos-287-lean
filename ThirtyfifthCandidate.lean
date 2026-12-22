module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyfifthP : Nat := 205491471093744849*2^3490+1
def thirtyfifthQ : Nat := 2*thirtyfifthP - 1
def thirtyfifthCut : Nat := thirtyfifthQ
def thirtyfifthU : Nat := 173*(thirtyfifthCut/64)

theorem thirtyfifthP_prime : thirtyfifthP.Prime := by
  apply prime_of_two_power_modular_checks thirtyfifthP 3489 5 3550 <;> decide +kernel
theorem thirtyfifthQ_prime : thirtyfifthQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyfifthQ 3489 5 3550 <;> decide +kernel
theorem thirtyfifthWindow : intervalExcluded (thirtyfifthCut+1) thirtyfifthU := by
  simpa [thirtyfifthCut,thirtyfifthU,thirtyfifthQ,show 2*thirtyfifthP-1+1 = 2*thirtyfifthP by decide +kernel]
    using reflectedPrimePair thirtyfifthP thirtyfifthP_prime thirtyfifthQ_prime (by decide +kernel)

#print axioms thirtyfifthWindow
end Erdos287
