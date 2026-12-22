module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def sixteenthP : Nat := 20713685445*2^3486+1
def sixteenthQ : Nat := 2*sixteenthP - 1
def sixteenthCut : Nat := sixteenthQ
def sixteenthU : Nat := 173*(sixteenthCut/64)

theorem sixteenthP_prime : sixteenthP.Prime := by
  apply prime_of_two_power_modular_checks sixteenthP 3485 7 3523 <;> decide +kernel
theorem sixteenthQ_prime : sixteenthQ.Prime := by
  apply prime_of_two_power_modular_checks sixteenthQ 3485 13 3523 <;> decide +kernel
theorem sixteenthWindow : intervalExcluded (sixteenthCut+1) sixteenthU := by
  simpa [sixteenthCut,sixteenthU,sixteenthQ,show 2*sixteenthP-1+1 = 2*sixteenthP by decide +kernel]
    using reflectedPrimePair sixteenthP sixteenthP_prime sixteenthQ_prime (by decide +kernel)

#print axioms sixteenthWindow
end Erdos287
