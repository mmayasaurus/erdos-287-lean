module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def seventeenthP : Nat := 895865635542*2^3482+1
def seventeenthQ : Nat := 2*seventeenthP - 1
def seventeenthCut : Nat := seventeenthQ
def seventeenthU : Nat := 173*(seventeenthCut/64)

theorem seventeenthP_prime : seventeenthP.Prime := by
  apply prime_of_two_power_modular_checks seventeenthP 3481 7 3524 <;> decide +kernel
theorem seventeenthQ_prime : seventeenthQ.Prime := by
  apply prime_of_two_power_modular_checks seventeenthQ 3481 5 3524 <;> decide +kernel
theorem seventeenthWindow : intervalExcluded (seventeenthCut+1) seventeenthU := by
  simpa [seventeenthCut,seventeenthU,seventeenthQ,show 2*seventeenthP-1+1 = 2*seventeenthP by decide +kernel]
    using reflectedPrimePair seventeenthP seventeenthP_prime seventeenthQ_prime (by decide +kernel)

#print axioms seventeenthWindow
end Erdos287
