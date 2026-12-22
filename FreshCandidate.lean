module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def freshP : Nat := 7514446017*2^3466+1
def freshQ : Nat := 2*freshP - 1
def freshCut : Nat := freshQ
def freshU : Nat := 173*(freshCut/64)

theorem freshP_prime : freshP.Prime := by
  apply prime_of_two_power_modular_checks freshP 3465 7 3510 <;> decide +kernel

theorem freshQ_prime : freshQ.Prime := by
  apply prime_of_two_power_modular_checks freshQ 3465 5 3510 <;> decide +kernel

theorem freshWindow : intervalExcluded (freshCut+1) freshU := by
  simpa [freshCut,freshU,freshQ,show 2*freshP-1+1 = 2*freshP by decide +kernel]
    using reflectedPrimePair freshP freshP_prime freshQ_prime (by decide +kernel)

#print axioms freshWindow
end Erdos287
