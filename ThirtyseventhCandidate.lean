module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyseventhP : Nat := 375375624896551566*2^3492+1
def thirtyseventhQ : Nat := 2*thirtyseventhP - 1
def thirtyseventhCut : Nat := thirtyseventhQ
def thirtyseventhU : Nat := 173*(thirtyseventhCut/64)

theorem thirtyseventhP_prime : thirtyseventhP.Prime := by
  apply prime_of_two_power_modular_checks thirtyseventhP 3491 5 3553 <;> decide +kernel
theorem thirtyseventhQ_prime : thirtyseventhQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyseventhQ 3491 5 3553 <;> decide +kernel
theorem thirtyseventhWindow : intervalExcluded (thirtyseventhCut+1) thirtyseventhU := by
  simpa [thirtyseventhCut,thirtyseventhU,thirtyseventhQ,show 2*thirtyseventhP-1+1 = 2*thirtyseventhP by decide +kernel]
    using reflectedPrimePair thirtyseventhP thirtyseventhP_prime thirtyseventhQ_prime (by decide +kernel)

#print axioms thirtyseventhWindow
end Erdos287
