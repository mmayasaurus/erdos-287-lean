module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftiethP : Nat := 143822182550169*2^3522+1
def fiftiethQ : Nat := 2*fiftiethP - 1
def fiftiethCut : Nat := fiftiethQ
def fiftiethU : Nat := 173*(fiftiethCut/64)

theorem fiftiethP_prime : fiftiethP.Prime := by
  apply prime_of_two_power_modular_checks fiftiethP 3521 5 3572 <;> decide +kernel
theorem fiftiethQ_prime : fiftiethQ.Prime := by
  apply prime_of_two_power_modular_checks fiftiethQ 3521 5 3572 <;> decide +kernel
theorem fiftiethWindow : intervalExcluded (fiftiethCut+1) fiftiethU := by
  simpa [fiftiethCut,fiftiethU,fiftiethQ,show 2*fiftiethP-1+1 = 2*fiftiethP by decide +kernel]
    using reflectedPrimePair fiftiethP fiftiethP_prime fiftiethQ_prime (by decide +kernel)

#print axioms fiftiethWindow
end Erdos287
