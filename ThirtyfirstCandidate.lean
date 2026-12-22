module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyfirstP : Nat := 15764827848522543729*2^3478+1
def thirtyfirstQ : Nat := 2*thirtyfirstP - 1
def thirtyfirstCut : Nat := thirtyfirstQ
def thirtyfirstU : Nat := 173*(thirtyfirstCut/64)

theorem thirtyfirstP_prime : thirtyfirstP.Prime := by
  apply prime_of_two_power_modular_checks thirtyfirstP 3477 5 3544 <;> decide +kernel
theorem thirtyfirstQ_prime : thirtyfirstQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyfirstQ 3477 5 3544 <;> decide +kernel
theorem thirtyfirstWindow : intervalExcluded (thirtyfirstCut+1) thirtyfirstU := by
  simpa [thirtyfirstCut,thirtyfirstU,thirtyfirstQ,show 2*thirtyfirstP-1+1 = 2*thirtyfirstP by decide +kernel]
    using reflectedPrimePair thirtyfirstP thirtyfirstP_prime thirtyfirstQ_prime (by decide +kernel)

#print axioms thirtyfirstWindow
end Erdos287
