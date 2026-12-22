module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentysecondP : Nat := 7993160070645*2^3486+1
def twentysecondQ : Nat := 2*twentysecondP - 1
def twentysecondCut : Nat := twentysecondQ
def twentysecondU : Nat := 173*(twentysecondCut/64)

theorem twentysecondP_prime : twentysecondP.Prime := by
  apply prime_of_two_power_modular_checks twentysecondP 3485 11 3531 <;> decide +kernel
theorem twentysecondQ_prime : twentysecondQ.Prime := by
  apply prime_of_two_power_modular_checks twentysecondQ 3485 7 3531 <;> decide +kernel
theorem twentysecondWindow : intervalExcluded (twentysecondCut+1) twentysecondU := by
  simpa [twentysecondCut,twentysecondU,twentysecondQ,show 2*twentysecondP-1+1 = 2*twentysecondP by decide +kernel]
    using reflectedPrimePair twentysecondP twentysecondP_prime twentysecondQ_prime (by decide +kernel)

#print axioms twentysecondWindow
end Erdos287
