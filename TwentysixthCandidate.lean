module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentysixthP : Nat := 1666781496522*2^3494+1
def twentysixthQ : Nat := 2*twentysixthP - 1
def twentysixthCut : Nat := twentysixthQ
def twentysixthU : Nat := 173*(twentysixthCut/64)

theorem twentysixthP_prime : twentysixthP.Prime := by
  apply prime_of_two_power_modular_checks twentysixthP 3493 11 3537 <;> decide +kernel
theorem twentysixthQ_prime : twentysixthQ.Prime := by
  apply prime_of_two_power_modular_checks twentysixthQ 3493 5 3537 <;> decide +kernel
theorem twentysixthWindow : intervalExcluded (twentysixthCut+1) twentysixthU := by
  simpa [twentysixthCut,twentysixthU,twentysixthQ,show 2*twentysixthP-1+1 = 2*twentysixthP by decide +kernel]
    using reflectedPrimePair twentysixthP twentysixthP_prime twentysixthQ_prime (by decide +kernel)

#print axioms twentysixthWindow
end Erdos287
