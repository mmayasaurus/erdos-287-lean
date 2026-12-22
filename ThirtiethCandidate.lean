module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtiethP : Nat := 91126172534819568*2^3484+1
def thirtiethQ : Nat := 2*thirtiethP - 1
def thirtiethCut : Nat := thirtiethQ
def thirtiethU : Nat := 173*(thirtiethCut/64)

theorem thirtiethP_prime : thirtiethP.Prime := by
  apply prime_of_two_power_modular_checks thirtiethP 3483 7 3543 <;> decide +kernel
theorem thirtiethQ_prime : thirtiethQ.Prime := by
  apply prime_of_two_power_modular_checks thirtiethQ 3483 5 3543 <;> decide +kernel
theorem thirtiethWindow : intervalExcluded (thirtiethCut+1) thirtiethU := by
  simpa [thirtiethCut,thirtiethU,thirtiethQ,show 2*thirtiethP-1+1 = 2*thirtiethP by decide +kernel]
    using reflectedPrimePair thirtiethP thirtiethP_prime thirtiethQ_prime (by decide +kernel)

#print axioms thirtiethWindow
end Erdos287
