module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def nineteenthP : Nat := 6323283393*2^3492+1
def nineteenthQ : Nat := 2*nineteenthP - 1
def nineteenthCut : Nat := nineteenthQ
def nineteenthU : Nat := 173*(nineteenthCut/64)

theorem nineteenthP_prime : nineteenthP.Prime := by
  apply prime_of_two_power_modular_checks nineteenthP 3491 17 3527 <;> decide +kernel
theorem nineteenthQ_prime : nineteenthQ.Prime := by
  apply prime_of_two_power_modular_checks nineteenthQ 3491 5 3527 <;> decide +kernel
theorem nineteenthWindow : intervalExcluded (nineteenthCut+1) nineteenthU := by
  simpa [nineteenthCut,nineteenthU,nineteenthQ,show 2*nineteenthP-1+1 = 2*nineteenthP by decide +kernel]
    using reflectedPrimePair nineteenthP nineteenthP_prime nineteenthQ_prime (by decide +kernel)

#print axioms nineteenthWindow
end Erdos287
