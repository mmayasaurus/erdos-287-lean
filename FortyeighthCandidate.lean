module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyeighthP : Nat := 2519437494293115*2^3515+1
def fortyeighthQ : Nat := 2*fortyeighthP - 1
def fortyeighthCut : Nat := fortyeighthQ
def fortyeighthU : Nat := 173*(fortyeighthCut/64)

theorem fortyeighthP_prime : fortyeighthP.Prime := by
  apply prime_of_two_power_modular_checks fortyeighthP 3514 7 3569 <;> decide +kernel
theorem fortyeighthQ_prime : fortyeighthQ.Prime := by
  apply prime_of_two_power_modular_checks fortyeighthQ 3514 7 3569 <;> decide +kernel
theorem fortyeighthWindow : intervalExcluded (fortyeighthCut+1) fortyeighthU := by
  simpa [fortyeighthCut,fortyeighthU,fortyeighthQ,show 2*fortyeighthP-1+1 = 2*fortyeighthP by decide +kernel]
    using reflectedPrimePair fortyeighthP fortyeighthP_prime fortyeighthQ_prime (by decide +kernel)

#print axioms fortyeighthWindow
end Erdos287
