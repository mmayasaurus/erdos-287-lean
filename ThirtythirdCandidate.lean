module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def thirtythirdP : Nat := 112491973083964803*2^3488+1
def thirtythirdQ : Nat := 2*thirtythirdP - 1
def thirtythirdCut : Nat := thirtythirdQ
def thirtythirdU : Nat := 173*(thirtythirdCut/64)

theorem thirtythirdP_prime : thirtythirdP.Prime := by
  apply prime_of_two_power_modular_checks thirtythirdP 3487 13 3547 <;> decide +kernel
theorem thirtythirdQ_prime : thirtythirdQ.Prime := by
  apply prime_of_two_power_modular_checks thirtythirdQ 3487 5 3547 <;> decide +kernel
theorem thirtythirdWindow : intervalExcluded (thirtythirdCut+1) thirtythirdU := by
  simpa [thirtythirdCut,thirtythirdU,thirtythirdQ,show 2*thirtythirdP-1+1 = 2*thirtythirdP by decide +kernel]
    using reflectedPrimePair thirtythirdP thirtythirdP_prime thirtythirdQ_prime (by decide +kernel)

#print axioms thirtythirdWindow
end Erdos287
