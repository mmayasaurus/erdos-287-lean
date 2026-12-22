module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftythirdP : Nat := 22192910232003*2^3529+1
def fiftythirdQ : Nat := 2*fiftythirdP - 1
def fiftythirdCut : Nat := fiftythirdQ
def fiftythirdU : Nat := 173*(fiftythirdCut/64)

theorem fiftythirdP_prime : fiftythirdP.Prime := by
  apply prime_of_two_power_modular_checks fiftythirdP 3528 5 3576 <;> decide +kernel
theorem fiftythirdQ_prime : fiftythirdQ.Prime := by
  apply prime_of_two_power_modular_checks fiftythirdQ 3528 5 3576 <;> decide +kernel
theorem fiftythirdWindow : intervalExcluded (fiftythirdCut+1) fiftythirdU := by
  simpa [fiftythirdCut,fiftythirdU,fiftythirdQ,show 2*fiftythirdP-1+1 = 2*fiftythirdP by decide +kernel]
    using reflectedPrimePair fiftythirdP fiftythirdP_prime fiftythirdQ_prime (by decide +kernel)

#print axioms fiftythirdWindow
end Erdos287
