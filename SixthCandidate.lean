module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def sixthP : Nat := 16883170056*2^3472+1
def sixthQ : Nat := 2*sixthP - 1
def sixthCut : Nat := sixthQ
def sixthU : Nat := 173*(sixthCut/64)

theorem sixthP_prime : sixthP.Prime := by
  apply prime_of_two_power_modular_checks sixthP 3471 5 3510 <;> decide +kernel
theorem sixthQ_prime : sixthQ.Prime := by
  apply prime_of_two_power_modular_checks sixthQ 3471 5 3510 <;> decide +kernel
theorem sixthWindow : intervalExcluded (sixthCut+1) sixthU := by
  simpa [sixthCut,sixthU,sixthQ,show 2*sixthP-1+1 = 2*sixthP by decide +kernel]
    using reflectedPrimePair sixthP sixthP_prime sixthQ_prime (by decide +kernel)

#print axioms sixthWindow
end Erdos287
