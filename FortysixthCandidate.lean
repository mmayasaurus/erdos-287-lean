module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortysixthP : Nat := 88269627832320726*2^3507+1
def fortysixthQ : Nat := 2*fortysixthP - 1
def fortysixthCut : Nat := fortysixthQ
def fortysixthU : Nat := 173*(fortysixthCut/64)

theorem fortysixthP_prime : fortysixthP.Prime := by
  apply prime_of_two_power_modular_checks fortysixthP 3506 13 3566 <;> decide +kernel
theorem fortysixthQ_prime : fortysixthQ.Prime := by
  apply prime_of_two_power_modular_checks fortysixthQ 3506 5 3566 <;> decide +kernel
theorem fortysixthWindow : intervalExcluded (fortysixthCut+1) fortysixthU := by
  simpa [fortysixthCut,fortysixthU,fortysixthQ,show 2*fortysixthP-1+1 = 2*fortysixthP by decide +kernel]
    using reflectedPrimePair fortysixthP fortysixthP_prime fortysixthQ_prime (by decide +kernel)

#print axioms fortysixthWindow
end Erdos287
