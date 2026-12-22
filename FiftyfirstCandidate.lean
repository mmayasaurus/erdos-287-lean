module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftyfirstP : Nat := 48596166953565*2^3525+1
def fiftyfirstQ : Nat := 2*fiftyfirstP - 1
def fiftyfirstCut : Nat := fiftyfirstQ
def fiftyfirstU : Nat := 173*(fiftyfirstCut/64)

theorem fiftyfirstP_prime : fiftyfirstP.Prime := by
  apply prime_of_two_power_modular_checks fiftyfirstP 3524 19 3573 <;> decide +kernel
theorem fiftyfirstQ_prime : fiftyfirstQ.Prime := by
  apply prime_of_two_power_modular_checks fiftyfirstQ 3524 17 3573 <;> decide +kernel
theorem fiftyfirstWindow : intervalExcluded (fiftyfirstCut+1) fiftyfirstU := by
  simpa [fiftyfirstCut,fiftyfirstU,fiftyfirstQ,show 2*fiftyfirstP-1+1 = 2*fiftyfirstP by decide +kernel]
    using reflectedPrimePair fiftyfirstP fiftyfirstP_prime fiftyfirstQ_prime (by decide +kernel)

#print axioms fiftyfirstWindow
end Erdos287
