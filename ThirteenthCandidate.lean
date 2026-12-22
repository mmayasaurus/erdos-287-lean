module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirteenthP : Nat := 1084715760*2^3486+1
def thirteenthQ : Nat := 2*thirteenthP - 1
def thirteenthCut : Nat := thirteenthQ
def thirteenthU : Nat := 173*(thirteenthCut/64)

theorem thirteenthP_prime : thirteenthP.Prime := by
  apply prime_of_two_power_modular_checks thirteenthP 3485 7 3519 <;> decide +kernel
theorem thirteenthQ_prime : thirteenthQ.Prime := by
  apply prime_of_two_power_modular_checks thirteenthQ 3485 7 3519 <;> decide +kernel
theorem thirteenthWindow : intervalExcluded (thirteenthCut+1) thirteenthU := by
  simpa [thirteenthCut,thirteenthU,thirteenthQ,show 2*thirteenthP-1+1 = 2*thirteenthP by decide +kernel]
    using reflectedPrimePair thirteenthP thirteenthP_prime thirteenthQ_prime (by decide +kernel)

#print axioms thirteenthWindow
end Erdos287
