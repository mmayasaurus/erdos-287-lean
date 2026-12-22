module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def eighteenthP : Nat := 146236713*2^3496+1
def eighteenthQ : Nat := 2*eighteenthP - 1
def eighteenthCut : Nat := eighteenthQ
def eighteenthU : Nat := 173*(eighteenthCut/64)

theorem eighteenthP_prime : eighteenthP.Prime := by
  apply prime_of_two_power_modular_checks eighteenthP 3495 13 3526 <;> decide +kernel
theorem eighteenthQ_prime : eighteenthQ.Prime := by
  apply prime_of_two_power_modular_checks eighteenthQ 3495 5 3526 <;> decide +kernel
theorem eighteenthWindow : intervalExcluded (eighteenthCut+1) eighteenthU := by
  simpa [eighteenthCut,eighteenthU,eighteenthQ,show 2*eighteenthP-1+1 = 2*eighteenthP by decide +kernel]
    using reflectedPrimePair eighteenthP eighteenthP_prime eighteenthQ_prime (by decide +kernel)

#print axioms eighteenthWindow
end Erdos287
