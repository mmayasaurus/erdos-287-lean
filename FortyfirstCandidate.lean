module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyfirstP : Nat := 1252594793209965093*2^3496+1
def fortyfirstQ : Nat := 2*fortyfirstP - 1
def fortyfirstCut : Nat := fortyfirstQ
def fortyfirstU : Nat := 173*(fortyfirstCut/64)

theorem fortyfirstP_prime : fortyfirstP.Prime := by
  apply prime_of_two_power_modular_checks fortyfirstP 3495 17 3559 <;> decide +kernel
theorem fortyfirstQ_prime : fortyfirstQ.Prime := by
  apply prime_of_two_power_modular_checks fortyfirstQ 3495 5 3559 <;> decide +kernel
theorem fortyfirstWindow : intervalExcluded (fortyfirstCut+1) fortyfirstU := by
  simpa [fortyfirstCut,fortyfirstU,fortyfirstQ,show 2*fortyfirstP-1+1 = 2*fortyfirstP by decide +kernel]
    using reflectedPrimePair fortyfirstP fortyfirstP_prime fortyfirstQ_prime (by decide +kernel)

#print axioms fortyfirstWindow
end Erdos287
