module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fourthP : Nat := 147901180632*2^3466+1
def fourthQ : Nat := 2*fourthP - 1
def fourthCut : Nat := fourthQ
def fourthU : Nat := 173*(fourthCut/64)

theorem fourthP_prime : fourthP.Prime := by
  apply prime_of_two_power_modular_checks fourthP 3465 7 3510 <;> decide +kernel
theorem fourthQ_prime : fourthQ.Prime := by
  apply prime_of_two_power_modular_checks fourthQ 3465 5 3510 <;> decide +kernel
theorem fourthWindow : intervalExcluded (fourthCut+1) fourthU := by
  simpa [fourthCut,fourthU,fourthQ,show 2*fourthP-1+1 = 2*fourthP by decide +kernel]
    using reflectedPrimePair fourthP fourthP_prime fourthQ_prime (by decide +kernel)

#print axioms fourthWindow
end Erdos287
