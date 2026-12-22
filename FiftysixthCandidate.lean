module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftysixthP : Nat := 14026928458918473*2^3524+1
def fiftysixthQ : Nat := 2*fiftysixthP - 1
def fiftysixthCut : Nat := fiftysixthQ
def fiftysixthU : Nat := 173*(fiftysixthCut/64)

theorem fiftysixthP_prime : fiftysixthP.Prime := by
  apply prime_of_two_power_modular_checks fiftysixthP 3523 11 3580 <;> decide +kernel
theorem fiftysixthQ_prime : fiftysixthQ.Prime := by
  apply prime_of_two_power_modular_checks fiftysixthQ 3523 5 3580 <;> decide +kernel
theorem fiftysixthWindow : intervalExcluded (fiftysixthCut+1) fiftysixthU := by
  simpa [fiftysixthCut,fiftysixthU,fiftysixthQ,show 2*fiftysixthP-1+1 = 2*fiftysixthP by decide +kernel]
    using reflectedPrimePair fiftysixthP fiftysixthP_prime fiftysixthQ_prime (by decide +kernel)

#print axioms fiftysixthWindow
end Erdos287
