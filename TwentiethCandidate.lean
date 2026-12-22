module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentiethP : Nat := 273480511545*2^3488+1
def twentiethQ : Nat := 2*twentiethP - 1
def twentiethCut : Nat := twentiethQ
def twentiethU : Nat := 173*(twentiethCut/64)

theorem twentiethP_prime : twentiethP.Prime := by
  apply prime_of_two_power_modular_checks twentiethP 3487 7 3528 <;> decide +kernel
theorem twentiethQ_prime : twentiethQ.Prime := by
  apply prime_of_two_power_modular_checks twentiethQ 3487 11 3528 <;> decide +kernel
theorem twentiethWindow : intervalExcluded (twentiethCut+1) twentiethU := by
  simpa [twentiethCut,twentiethU,twentiethQ,show 2*twentiethP-1+1 = 2*twentiethP by decide +kernel]
    using reflectedPrimePair twentiethP twentiethP_prime twentiethQ_prime (by decide +kernel)

#print axioms twentiethWindow
end Erdos287
