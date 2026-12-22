module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyfirstP : Nat := 11828030660826*2^3484+1
def twentyfirstQ : Nat := 2*twentyfirstP - 1
def twentyfirstCut : Nat := twentyfirstQ
def twentyfirstU : Nat := 173*(twentyfirstCut/64)

theorem twentyfirstP_prime : twentyfirstP.Prime := by
  apply prime_of_two_power_modular_checks twentyfirstP 3483 5 3530 <;> decide +kernel
theorem twentyfirstQ_prime : twentyfirstQ.Prime := by
  apply prime_of_two_power_modular_checks twentyfirstQ 3483 5 3530 <;> decide +kernel
theorem twentyfirstWindow : intervalExcluded (twentyfirstCut+1) twentyfirstU := by
  simpa [twentyfirstCut,twentyfirstU,twentyfirstQ,show 2*twentyfirstP-1+1 = 2*twentyfirstP by decide +kernel]
    using reflectedPrimePair twentyfirstP twentyfirstP_prime twentyfirstQ_prime (by decide +kernel)

#print axioms twentyfirstWindow
end Erdos287
