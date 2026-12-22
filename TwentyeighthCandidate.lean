module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def twentyeighthP : Nat := 48715919703546*2^3492+1
def twentyeighthQ : Nat := 2*twentyeighthP - 1
def twentyeighthCut : Nat := twentyeighthQ
def twentyeighthU : Nat := 173*(twentyeighthCut/64)

theorem twentyeighthP_prime : twentyeighthP.Prime := by
  apply prime_of_two_power_modular_checks twentyeighthP 3491 5 3540 <;> decide +kernel
theorem twentyeighthQ_prime : twentyeighthQ.Prime := by
  apply prime_of_two_power_modular_checks twentyeighthQ 3491 5 3540 <;> decide +kernel
theorem twentyeighthWindow : intervalExcluded (twentyeighthCut+1) twentyeighthU := by
  simpa [twentyeighthCut,twentyeighthU,twentyeighthQ,show 2*twentyeighthP-1+1 = 2*twentyeighthP by decide +kernel]
    using reflectedPrimePair twentyeighthP twentyeighthP_prime twentyeighthQ_prime (by decide +kernel)

#print axioms twentyeighthWindow
end Erdos287
