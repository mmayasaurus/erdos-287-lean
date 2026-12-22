module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def eleventhP : Nat := 152262333420*2^3476+1
def eleventhQ : Nat := 2*eleventhP - 1
def eleventhCut : Nat := eleventhQ
def eleventhU : Nat := 173*(eleventhCut/64)

theorem eleventhP_prime : eleventhP.Prime := by
  apply prime_of_two_power_modular_checks eleventhP 3475 7 3516 <;> decide +kernel
theorem eleventhQ_prime : eleventhQ.Prime := by
  apply prime_of_two_power_modular_checks eleventhQ 3475 13 3516 <;> decide +kernel
theorem eleventhWindow : intervalExcluded (eleventhCut+1) eleventhU := by
  simpa [eleventhCut,eleventhU,eleventhQ,show 2*eleventhP-1+1 = 2*eleventhP by decide +kernel]
    using reflectedPrimePair eleventhP eleventhP_prime eleventhQ_prime (by decide +kernel)

#print axioms eleventhWindow
end Erdos287
