module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtysixthP : Nat := 138867283199091666*2^3492+1
def thirtysixthQ : Nat := 2*thirtysixthP - 1
def thirtysixthCut : Nat := thirtysixthQ
def thirtysixthU : Nat := 173*(thirtysixthCut/64)

theorem thirtysixthP_prime : thirtysixthP.Prime := by
  apply prime_of_two_power_modular_checks thirtysixthP 3491 5 3551 <;> decide +kernel
theorem thirtysixthQ_prime : thirtysixthQ.Prime := by
  apply prime_of_two_power_modular_checks thirtysixthQ 3491 5 3551 <;> decide +kernel
theorem thirtysixthWindow : intervalExcluded (thirtysixthCut+1) thirtysixthU := by
  simpa [thirtysixthCut,thirtysixthU,thirtysixthQ,show 2*thirtysixthP-1+1 = 2*thirtysixthP by decide +kernel]
    using reflectedPrimePair thirtysixthP thirtysixthP_prime thirtysixthQ_prime (by decide +kernel)

#print axioms thirtysixthWindow
end Erdos287
