module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fifteenthP : Nat := 30653571750*2^3484+1
def fifteenthQ : Nat := 2*fifteenthP - 1
def fifteenthCut : Nat := fifteenthQ
def fifteenthU : Nat := 173*(fifteenthCut/64)

theorem fifteenthP_prime : fifteenthP.Prime := by
  apply prime_of_two_power_modular_checks fifteenthP 3483 11 3521 <;> decide +kernel
theorem fifteenthQ_prime : fifteenthQ.Prime := by
  apply prime_of_two_power_modular_checks fifteenthQ 3483 7 3521 <;> decide +kernel
theorem fifteenthWindow : intervalExcluded (fifteenthCut+1) fifteenthU := by
  simpa [fifteenthCut,fifteenthU,fifteenthQ,show 2*fifteenthP-1+1 = 2*fifteenthP by decide +kernel]
    using reflectedPrimePair fifteenthP fifteenthP_prime fifteenthQ_prime (by decide +kernel)

#print axioms fifteenthWindow
end Erdos287
