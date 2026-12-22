module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtysecondP : Nat := 10653575069508341478*2^3480+1
def thirtysecondQ : Nat := 2*thirtysecondP - 1
def thirtysecondCut : Nat := thirtysecondQ
def thirtysecondU : Nat := 173*(thirtysecondCut/64)

theorem thirtysecondP_prime : thirtysecondP.Prime := by
  apply prime_of_two_power_modular_checks thirtysecondP 3479 7 3546 <;> decide +kernel
theorem thirtysecondQ_prime : thirtysecondQ.Prime := by
  apply prime_of_two_power_modular_checks thirtysecondQ 3479 5 3546 <;> decide +kernel
theorem thirtysecondWindow : intervalExcluded (thirtysecondCut+1) thirtysecondU := by
  simpa [thirtysecondCut,thirtysecondU,thirtysecondQ,show 2*thirtysecondP-1+1 = 2*thirtysecondP by decide +kernel]
    using reflectedPrimePair thirtysecondP thirtysecondP_prime thirtysecondQ_prime (by decide +kernel)

#print axioms thirtysecondWindow
end Erdos287
