module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ninthP : Nat := 20839483158*2^3476+1
def ninthQ : Nat := 2*ninthP - 1
def ninthCut : Nat := ninthQ
def ninthU : Nat := 173*(ninthCut/64)

theorem ninthP_prime : ninthP.Prime := by
  apply prime_of_two_power_modular_checks ninthP 3475 7 3520 <;> decide +kernel
theorem ninthQ_prime : ninthQ.Prime := by
  apply prime_of_two_power_modular_checks ninthQ 3475 5 3520 <;> decide +kernel
theorem ninthWindow : intervalExcluded (ninthCut+1) ninthU := by
  simpa [ninthCut,ninthU,ninthQ,show 2*ninthP-1+1 = 2*ninthP by decide +kernel]
    using reflectedPrimePair ninthP ninthP_prime ninthQ_prime (by decide +kernel)

#print axioms ninthWindow
end Erdos287
