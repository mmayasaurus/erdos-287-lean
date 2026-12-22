module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftysecondP : Nat := 32840377889862*2^3527+1
def fiftysecondQ : Nat := 2*fiftysecondP - 1
def fiftysecondCut : Nat := fiftysecondQ
def fiftysecondU : Nat := 173*(fiftysecondCut/64)

theorem fiftysecondP_prime : fiftysecondP.Prime := by
  apply prime_of_two_power_modular_checks fiftysecondP 3526 5 3574 <;> decide +kernel
theorem fiftysecondQ_prime : fiftysecondQ.Prime := by
  apply prime_of_two_power_modular_checks fiftysecondQ 3526 5 3574 <;> decide +kernel
theorem fiftysecondWindow : intervalExcluded (fiftysecondCut+1) fiftysecondU := by
  simpa [fiftysecondCut,fiftysecondU,fiftysecondQ,show 2*fiftysecondP-1+1 = 2*fiftysecondP by decide +kernel]
    using reflectedPrimePair fiftysecondP fiftysecondP_prime fiftysecondQ_prime (by decide +kernel)

#print axioms fiftysecondWindow
end Erdos287
