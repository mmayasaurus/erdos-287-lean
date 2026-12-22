module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def eighthP : Nat := 30839051832*2^3474+1
def eighthQ : Nat := 2*eighthP - 1
def eighthCut : Nat := eighthQ
def eighthU : Nat := 173*(eighthCut/64)

theorem eighthP_prime : eighthP.Prime := by
  apply prime_of_two_power_modular_checks eighthP 3473 31 3510 <;> decide +kernel
theorem eighthQ_prime : eighthQ.Prime := by
  apply prime_of_two_power_modular_checks eighthQ 3473 5 3510 <;> decide +kernel
theorem eighthWindow : intervalExcluded (eighthCut+1) eighthU := by
  simpa [eighthCut,eighthU,eighthQ,show 2*eighthP-1+1 = 2*eighthP by decide +kernel]
    using reflectedPrimePair eighthP eighthP_prime eighthQ_prime (by decide +kernel)

#print axioms eighthWindow
end Erdos287
