module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortiethP : Nat := 115846917291202944*2^3498+1
def fortiethQ : Nat := 2*fortiethP - 1
def fortiethCut : Nat := fortiethQ
def fortiethU : Nat := 173*(fortiethCut/64)

theorem fortiethP_prime : fortiethP.Prime := by
  apply prime_of_two_power_modular_checks fortiethP 3497 5 3557 <;> decide +kernel
theorem fortiethQ_prime : fortiethQ.Prime := by
  apply prime_of_two_power_modular_checks fortiethQ 3497 5 3557 <;> decide +kernel
theorem fortiethWindow : intervalExcluded (fortiethCut+1) fortiethU := by
  simpa [fortiethCut,fortiethU,fortiethQ,show 2*fortiethP-1+1 = 2*fortiethP by decide +kernel]
    using reflectedPrimePair fortiethP fortiethP_prime fortiethQ_prime (by decide +kernel)

#print axioms fortiethWindow
end Erdos287
