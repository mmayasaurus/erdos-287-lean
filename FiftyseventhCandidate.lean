module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fiftyseventhP : Nat := 303332327923495503*2^3521+1
def fiftyseventhQ : Nat := 2*fiftyseventhP - 1
def fiftyseventhCut : Nat := fiftyseventhQ
def fiftyseventhU : Nat := 173*(fiftyseventhCut/64)

theorem fiftyseventhP_prime : fiftyseventhP.Prime := by
  apply prime_of_two_power_modular_checks fiftyseventhP 3520 5 3582 <;> decide +kernel
theorem fiftyseventhQ_prime : fiftyseventhQ.Prime := by
  apply prime_of_two_power_modular_checks fiftyseventhQ 3520 5 3582 <;> decide +kernel
theorem fiftyseventhWindow : intervalExcluded (fiftyseventhCut+1) fiftyseventhU := by
  simpa [fiftyseventhCut,fiftyseventhU,fiftyseventhQ,show 2*fiftyseventhP-1+1 = 2*fiftyseventhP by decide +kernel]
    using reflectedPrimePair fiftyseventhP fiftyseventhP_prime fiftyseventhQ_prime (by decide +kernel)

#print axioms fiftyseventhWindow
end Erdos287
