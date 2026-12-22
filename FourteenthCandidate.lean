module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fourteenthP : Nat := 44299350*2^3492+1
def fourteenthQ : Nat := 2*fourteenthP - 1
def fourteenthCut : Nat := fourteenthQ
def fourteenthU : Nat := 173*(fourteenthCut/64)

theorem fourteenthP_prime : fourteenthP.Prime := by
  apply prime_of_two_power_modular_checks fourteenthP 3491 7 3520 <;> decide +kernel
theorem fourteenthQ_prime : fourteenthQ.Prime := by
  apply prime_of_two_power_modular_checks fourteenthQ 3491 11 3520 <;> decide +kernel
theorem fourteenthWindow : intervalExcluded (fourteenthCut+1) fourteenthU := by
  simpa [fourteenthCut,fourteenthU,fourteenthQ,show 2*fourteenthP-1+1 = 2*fourteenthP by decide +kernel]
    using reflectedPrimePair fourteenthP fourteenthP_prime fourteenthQ_prime (by decide +kernel)

#print axioms fourteenthWindow
end Erdos287
