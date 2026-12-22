module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyfourthP : Nat := 228142690749*2^3494+1
def twentyfourthQ : Nat := 2*twentyfourthP - 1
def twentyfourthCut : Nat := twentyfourthQ
def twentyfourthU : Nat := 173*(twentyfourthCut/64)

theorem twentyfourthP_prime : twentyfourthP.Prime := by
  apply prime_of_two_power_modular_checks twentyfourthP 3493 5 3534 <;> decide +kernel
theorem twentyfourthQ_prime : twentyfourthQ.Prime := by
  apply prime_of_two_power_modular_checks twentyfourthQ 3493 5 3534 <;> decide +kernel
theorem twentyfourthWindow : intervalExcluded (twentyfourthCut+1) twentyfourthU := by
  simpa [twentyfourthCut,twentyfourthU,twentyfourthQ,show 2*twentyfourthP-1+1 = 2*twentyfourthP by decide +kernel]
    using reflectedPrimePair twentyfourthP twentyfourthP_prime twentyfourthQ_prime (by decide +kernel)

#print axioms twentyfourthWindow
end Erdos287
