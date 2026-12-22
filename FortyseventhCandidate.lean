module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def fortyseventhP : Nat := 3817661403746952945*2^3503+1
def fortyseventhQ : Nat := 2*fortyseventhP - 1
def fortyseventhCut : Nat := fortyseventhQ
def fortyseventhU : Nat := 173*(fortyseventhCut/64)

theorem fortyseventhP_prime : fortyseventhP.Prime := by
  apply prime_of_two_power_modular_checks fortyseventhP 3502 7 3567 <;> decide +kernel
theorem fortyseventhQ_prime : fortyseventhQ.Prime := by
  apply prime_of_two_power_modular_checks fortyseventhQ 3502 13 3567 <;> decide +kernel
theorem fortyseventhWindow : intervalExcluded (fortyseventhCut+1) fortyseventhU := by
  simpa [fortyseventhCut,fortyseventhU,fortyseventhQ,show 2*fortyseventhP-1+1 = 2*fortyseventhP by decide +kernel]
    using reflectedPrimePair fortyseventhP fortyseventhP_prime fortyseventhQ_prime (by decide +kernel)

#print axioms fortyseventhWindow
end Erdos287
