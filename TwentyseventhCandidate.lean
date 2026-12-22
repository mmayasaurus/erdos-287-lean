module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyseventhP : Nat := 288353198130546*2^3488+1
def twentyseventhQ : Nat := 2*twentyseventhP - 1
def twentyseventhCut : Nat := twentyseventhQ
def twentyseventhU : Nat := 173*(twentyseventhCut/64)

theorem twentyseventhP_prime : twentyseventhP.Prime := by
  apply prime_of_two_power_modular_checks twentyseventhP 3487 5 3539 <;> decide +kernel
theorem twentyseventhQ_prime : twentyseventhQ.Prime := by
  apply prime_of_two_power_modular_checks twentyseventhQ 3487 5 3539 <;> decide +kernel
theorem twentyseventhWindow : intervalExcluded (twentyseventhCut+1) twentyseventhU := by
  simpa [twentyseventhCut,twentyseventhU,twentyseventhQ,show 2*twentyseventhP-1+1 = 2*twentyseventhP by decide +kernel]
    using reflectedPrimePair twentyseventhP twentyseventhP_prime twentyseventhQ_prime (by decide +kernel)

#print axioms twentyseventhWindow
end Erdos287
