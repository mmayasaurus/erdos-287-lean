module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyfourthP : Nat := 12370264729936092399*2^3497+1
def fortyfourthQ : Nat := 2*fortyfourthP - 1
def fortyfourthCut : Nat := fortyfourthQ
def fortyfourthU : Nat := 173*(fortyfourthCut/64)

theorem fortyfourthP_prime : fortyfourthP.Prime := by
  apply prime_of_two_power_modular_checks fortyfourthP 3496 19 3563 <;> decide +kernel
theorem fortyfourthQ_prime : fortyfourthQ.Prime := by
  apply prime_of_two_power_modular_checks fortyfourthQ 3496 5 3563 <;> decide +kernel
theorem fortyfourthWindow : intervalExcluded (fortyfourthCut+1) fortyfourthU := by
  simpa [fortyfourthCut,fortyfourthU,fortyfourthQ,show 2*fortyfourthP-1+1 = 2*fortyfourthP by decide +kernel]
    using reflectedPrimePair fortyfourthP fortyfourthP_prime fortyfourthQ_prime (by decide +kernel)

#print axioms fortyfourthWindow
end Erdos287
