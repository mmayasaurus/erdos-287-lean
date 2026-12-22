module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def tenthP : Nat := 56328679830*2^3476+1
def tenthQ : Nat := 2*tenthP - 1
def tenthCut : Nat := tenthQ
def tenthU : Nat := 173*(tenthCut/64)

theorem tenthP_prime : tenthP.Prime := by
  apply prime_of_two_power_modular_checks tenthP 3475 7 3514 <;> decide +kernel
theorem tenthQ_prime : tenthQ.Prime := by
  apply prime_of_two_power_modular_checks tenthQ 3475 17 3514 <;> decide +kernel
theorem tenthWindow : intervalExcluded (tenthCut+1) tenthU := by
  simpa [tenthCut,tenthU,tenthQ,show 2*tenthP-1+1 = 2*tenthP by decide +kernel]
    using reflectedPrimePair tenthP tenthP_prime tenthQ_prime (by decide +kernel)

#print axioms tenthWindow
end Erdos287
