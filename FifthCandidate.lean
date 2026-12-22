module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fifthP : Nat := 399750454347*2^3466+1
def fifthQ : Nat := 2*fifthP - 1
def fifthCut : Nat := fifthQ
def fifthU : Nat := 173*(fifthCut/64)

theorem fifthP_prime : fifthP.Prime := by
  apply prime_of_two_power_modular_checks fifthP 3465 7 3510 <;> decide +kernel
theorem fifthQ_prime : fifthQ.Prime := by
  apply prime_of_two_power_modular_checks fifthQ 3465 5 3510 <;> decide +kernel
theorem fifthWindow : intervalExcluded (fifthCut+1) fifthU := by
  simpa [fifthCut,fifthU,fifthQ,show 2*fifthP-1+1 = 2*fifthP by decide +kernel]
    using reflectedPrimePair fifthP fifthP_prime fifthQ_prime (by decide +kernel)

#print axioms fifthWindow
end Erdos287
