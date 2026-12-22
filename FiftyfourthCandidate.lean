module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftyfourthP : Nat := 14997551258316*2^3531+1
def fiftyfourthQ : Nat := 2*fiftyfourthP - 1
def fiftyfourthCut : Nat := fiftyfourthQ
def fiftyfourthU : Nat := 173*(fiftyfourthCut/64)

theorem fiftyfourthP_prime : fiftyfourthP.Prime := by
  apply prime_of_two_power_modular_checks fiftyfourthP 3530 7 3577 <;> decide +kernel
theorem fiftyfourthQ_prime : fiftyfourthQ.Prime := by
  apply prime_of_two_power_modular_checks fiftyfourthQ 3530 5 3577 <;> decide +kernel
theorem fiftyfourthWindow : intervalExcluded (fiftyfourthCut+1) fiftyfourthU := by
  simpa [fiftyfourthCut,fiftyfourthU,fiftyfourthQ,show 2*fiftyfourthP-1+1 = 2*fiftyfourthP by decide +kernel]
    using reflectedPrimePair fiftyfourthP fiftyfourthP_prime fiftyfourthQ_prime (by decide +kernel)

#print axioms fiftyfourthWindow
end Erdos287
