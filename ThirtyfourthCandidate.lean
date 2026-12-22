module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyfourthP : Nat := 304079864741556156*2^3488+1
def thirtyfourthQ : Nat := 2*thirtyfourthP - 1
def thirtyfourthCut : Nat := thirtyfourthQ
def thirtyfourthU : Nat := 173*(thirtyfourthCut/64)

theorem thirtyfourthP_prime : thirtyfourthP.Prime := by
  apply prime_of_two_power_modular_checks thirtyfourthP 3487 5 3549 <;> decide +kernel
theorem thirtyfourthQ_prime : thirtyfourthQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyfourthQ 3487 5 3549 <;> decide +kernel
theorem thirtyfourthWindow : intervalExcluded (thirtyfourthCut+1) thirtyfourthU := by
  simpa [thirtyfourthCut,thirtyfourthU,thirtyfourthQ,show 2*thirtyfourthP-1+1 = 2*thirtyfourthP by decide +kernel]
    using reflectedPrimePair thirtyfourthP thirtyfourthP_prime thirtyfourthQ_prime (by decide +kernel)

#print axioms thirtyfourthWindow
end Erdos287
