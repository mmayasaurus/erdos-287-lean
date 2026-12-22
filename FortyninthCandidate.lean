module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyninthP : Nat := 1702588617865368*2^3517+1
def fortyninthQ : Nat := 2*fortyninthP - 1
def fortyninthCut : Nat := fortyninthQ
def fortyninthU : Nat := 173*(fortyninthCut/64)

theorem fortyninthP_prime : fortyninthP.Prime := by
  apply prime_of_two_power_modular_checks fortyninthP 3516 5 3570 <;> decide +kernel
theorem fortyninthQ_prime : fortyninthQ.Prime := by
  apply prime_of_two_power_modular_checks fortyninthQ 3516 5 3570 <;> decide +kernel
theorem fortyninthWindow : intervalExcluded (fortyninthCut+1) fortyninthU := by
  simpa [fortyninthCut,fortyninthU,fortyninthQ,show 2*fortyninthP-1+1 = 2*fortyninthP by decide +kernel]
    using reflectedPrimePair fortyninthP fortyninthP_prime fortyninthQ_prime (by decide +kernel)

#print axioms fortyninthWindow
end Erdos287
