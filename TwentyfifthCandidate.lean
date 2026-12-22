module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyfifthP : Nat := 9634581183*2^3500+1
def twentyfifthQ : Nat := 2*twentyfifthP - 1
def twentyfifthCut : Nat := twentyfifthQ
def twentyfifthU : Nat := 173*(twentyfifthCut/64)

theorem twentyfifthP_prime : twentyfifthP.Prime := by
  apply prime_of_two_power_modular_checks twentyfifthP 3499 7 3536 <;> decide +kernel
theorem twentyfifthQ_prime : twentyfifthQ.Prime := by
  apply prime_of_two_power_modular_checks twentyfifthQ 3499 5 3536 <;> decide +kernel
theorem twentyfifthWindow : intervalExcluded (twentyfifthCut+1) twentyfifthU := by
  simpa [twentyfifthCut,twentyfifthU,twentyfifthQ,show 2*twentyfifthP-1+1 = 2*twentyfifthP by decide +kernel]
    using reflectedPrimePair twentyfifthP twentyfifthP_prime twentyfifthQ_prime (by decide +kernel)

#print axioms twentyfifthWindow
end Erdos287
