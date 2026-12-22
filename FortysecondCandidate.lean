module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortysecondP : Nat := 26452502346099897*2^3503+1
def fortysecondQ : Nat := 2*fortysecondP - 1
def fortysecondCut : Nat := fortysecondQ
def fortysecondU : Nat := 173*(fortysecondCut/64)

theorem fortysecondP_prime : fortysecondP.Prime := by
  apply prime_of_two_power_modular_checks fortysecondP 3502 5 3560 <;> decide +kernel
theorem fortysecondQ_prime : fortysecondQ.Prime := by
  apply prime_of_two_power_modular_checks fortysecondQ 3502 5 3560 <;> decide +kernel
theorem fortysecondWindow : intervalExcluded (fortysecondCut+1) fortysecondU := by
  simpa [fortysecondCut,fortysecondU,fortysecondQ,show 2*fortysecondP-1+1 = 2*fortysecondP by decide +kernel]
    using reflectedPrimePair fortysecondP fortysecondP_prime fortysecondQ_prime (by decide +kernel)

#print axioms fortysecondWindow
end Erdos287
