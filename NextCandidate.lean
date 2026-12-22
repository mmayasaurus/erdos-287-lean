module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def nextP : Nat := 20251094949*2^3466+1
def nextQ : Nat := 2*nextP - 1
def nextCut : Nat := nextQ
def nextU : Nat := 173*(nextCut/64)

theorem nextP_prime : nextP.Prime := by
  apply prime_of_two_power_modular_checks nextP 3465 5 3510 <;> decide +kernel
theorem nextQ_prime : nextQ.Prime := by
  apply prime_of_two_power_modular_checks nextQ 3465 5 3510 <;> decide +kernel
theorem nextReflectedWindow : intervalExcluded (nextCut+1) nextU := by
  simpa [nextCut,nextU,nextQ,show 2*nextP-1+1 = 2*nextP by decide +kernel]
    using reflectedPrimePair nextP nextP_prime nextQ_prime (by decide +kernel)

#print axioms nextReflectedWindow
end Erdos287
