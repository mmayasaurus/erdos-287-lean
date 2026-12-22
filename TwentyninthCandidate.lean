module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyninthP : Nat := 8427854107345512*2^3486+1
def twentyninthQ : Nat := 2*twentyninthP - 1
def twentyninthCut : Nat := twentyninthQ
def twentyninthU : Nat := 173*(twentyninthCut/64)

theorem twentyninthP_prime : twentyninthP.Prime := by
  apply prime_of_two_power_modular_checks twentyninthP 3485 13 3541 <;> decide +kernel
theorem twentyninthQ_prime : twentyninthQ.Prime := by
  apply prime_of_two_power_modular_checks twentyninthQ 3485 5 3541 <;> decide +kernel
theorem twentyninthWindow : intervalExcluded (twentyninthCut+1) twentyninthU := by
  simpa [twentyninthCut,twentyninthU,twentyninthQ,show 2*twentyninthP-1+1 = 2*twentyninthP by decide +kernel]
    using reflectedPrimePair twentyninthP twentyninthP_prime twentyninthQ_prime (by decide +kernel)

#print axioms twentyninthWindow
end Erdos287
