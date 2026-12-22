module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtyeighthP : Nat := 16234995776775065931*2^3488+1
def thirtyeighthQ : Nat := 2*thirtyeighthP - 1
def thirtyeighthCut : Nat := thirtyeighthQ
def thirtyeighthU : Nat := 173*(thirtyeighthCut/64)

theorem thirtyeighthP_prime : thirtyeighthP.Prime := by
  apply prime_of_two_power_modular_checks thirtyeighthP 3487 5 3554 <;> decide +kernel
theorem thirtyeighthQ_prime : thirtyeighthQ.Prime := by
  apply prime_of_two_power_modular_checks thirtyeighthQ 3487 5 3554 <;> decide +kernel
theorem thirtyeighthWindow : intervalExcluded (thirtyeighthCut+1) thirtyeighthU := by
  simpa [thirtyeighthCut,thirtyeighthU,thirtyeighthQ,show 2*thirtyeighthP-1+1 = 2*thirtyeighthP by decide +kernel]
    using reflectedPrimePair thirtyeighthP thirtyeighthP_prime thirtyeighthQ_prime (by decide +kernel)

#print axioms thirtyeighthWindow
end Erdos287
