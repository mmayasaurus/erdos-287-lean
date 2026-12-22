module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twelfthP : Nat := 25722309405*2^3480+1
def twelfthQ : Nat := 2*twelfthP - 1
def twelfthCut : Nat := twelfthQ
def twelfthU : Nat := 173*(twelfthCut/64)

theorem twelfthP_prime : twelfthP.Prime := by
  apply prime_of_two_power_modular_checks twelfthP 3479 7 3517 <;> decide +kernel
theorem twelfthQ_prime : twelfthQ.Prime := by
  apply prime_of_two_power_modular_checks twelfthQ 3479 7 3517 <;> decide +kernel
theorem twelfthWindow : intervalExcluded (twelfthCut+1) twelfthU := by
  simpa [twelfthCut,twelfthU,twelfthQ,show 2*twelfthP-1+1 = 2*twelfthP by decide +kernel]
    using reflectedPrimePair twelfthP twelfthP_prime twelfthQ_prime (by decide +kernel)

#print axioms twelfthWindow
end Erdos287
