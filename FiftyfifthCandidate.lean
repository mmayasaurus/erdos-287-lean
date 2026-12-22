module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftyfifthP : Nat := 648644090597667*2^3527+1
def fiftyfifthQ : Nat := 2*fiftyfifthP - 1
def fiftyfifthCut : Nat := fiftyfifthQ
def fiftyfifthU : Nat := 173*(fiftyfifthCut/64)

theorem fiftyfifthP_prime : fiftyfifthP.Prime := by
  apply prime_of_two_power_modular_checks fiftyfifthP 3526 5 3579 <;> decide +kernel
theorem fiftyfifthQ_prime : fiftyfifthQ.Prime := by
  apply prime_of_two_power_modular_checks fiftyfifthQ 3526 5 3579 <;> decide +kernel
theorem fiftyfifthWindow : intervalExcluded (fiftyfifthCut+1) fiftyfifthU := by
  simpa [fiftyfifthCut,fiftyfifthU,fiftyfifthQ,show 2*fiftyfifthP-1+1 = 2*fiftyfifthP by decide +kernel]
    using reflectedPrimePair fiftyfifthP fiftyfifthP_prime fiftyfifthQ_prime (by decide +kernel)

#print axioms fiftyfifthWindow
end Erdos287
