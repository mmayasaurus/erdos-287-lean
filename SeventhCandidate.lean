module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def seventhP : Nat := 45635803245*2^3472+1
def seventhQ : Nat := 2*seventhP - 1
def seventhCut : Nat := seventhQ
def seventhU : Nat := 173*(seventhCut/64)

theorem seventhP_prime : seventhP.Prime := by
  apply prime_of_two_power_modular_checks seventhP 3471 11 3510 <;> decide +kernel
theorem seventhQ_prime : seventhQ.Prime := by
  apply prime_of_two_power_modular_checks seventhQ 3471 7 3510 <;> decide +kernel
theorem seventhWindow : intervalExcluded (seventhCut+1) seventhU := by
  simpa [seventhCut,seventhU,seventhQ,show 2*seventhP-1+1 = 2*seventhP by decide +kernel]
    using reflectedPrimePair seventhP seventhP_prime seventhQ_prime (by decide +kernel)

#print axioms seventhWindow
end Erdos287
