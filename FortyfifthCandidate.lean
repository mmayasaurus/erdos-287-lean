module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyfifthP : Nat := 522474560125392345*2^3503+1
def fortyfifthQ : Nat := 2*fortyfifthP - 1
def fortyfifthCut : Nat := fortyfifthQ
def fortyfifthU : Nat := 173*(fortyfifthCut/64)

theorem fortyfifthP_prime : fortyfifthP.Prime := by
  apply prime_of_two_power_modular_checks fortyfifthP 3502 11 3564 <;> decide +kernel
theorem fortyfifthQ_prime : fortyfifthQ.Prime := by
  apply prime_of_two_power_modular_checks fortyfifthQ 3502 7 3564 <;> decide +kernel
theorem fortyfifthWindow : intervalExcluded (fortyfifthCut+1) fortyfifthU := by
  simpa [fortyfifthCut,fortyfifthU,fortyfifthQ,show 2*fortyfifthP-1+1 = 2*fortyfifthP by decide +kernel]
    using reflectedPrimePair fortyfifthP fortyfifthP_prime fortyfifthQ_prime (by decide +kernel)

#print axioms fortyfifthWindow
end Erdos287
