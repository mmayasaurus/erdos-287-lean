module

public import CofactorMultiplierWindow
public import FrontierBatch45
public import CompactPrime

@[expose] public section


namespace Erdos287

def mult8H := (165451571:Nat)^127
def mult8N := 8*mult8H
def mult8P := mult8N+1
def mult8End := 27*mult8N/10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mult8primeQ : ∀ r, r ∣ 165451571 → 1 < r → r < 165451571 → False := by
  apply no_proper_divisor_by_trial 165451571 12863 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mult8primeP : ∀ r, r ∣ mult8P → 1 < r → r < mult8P → False := by
  have factor (n : Nat) : PrimeFactors (List.replicate n 165451571) := by
    induction n with
    | zero => exact PrimeFactors.nil
    | succ n ih => exact PrimeFactors.cons ⟨by decide,mult8primeQ⟩ ih
  refine no_proper_divisor_of_factored_order mult8P 3 3500
    (2::2::2::List.replicate 127 165451571) (by decide +kernel) (by decide +kernel)
    (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo
      (PrimeFactors.cons primeNatTwo (factor 127)))).all
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [List.mem_cons,List.mem_replicate] at hz
  have hh : z=2 ∨ z=165451571 := by omega
  rcases hh with rfl | rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mult8Window : intervalExcluded mult8P mult8End := by
  apply multiplier_window 165451571 126 8 mult8P 232792560 21 mult8End
    [1,2,3,4,5,6,7,8,9,10] [11,12,13,14,15,16,17,18,19,20,21]
  · decide
  · decide +kernel
  · exact mult8primeQ
  · exact mult8primeP
  · unfold mult8P mult8N mult8H
    rw [Nat.mul_comm 8]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem verifiedThroughMult8 : intervalExcluded 2 mult8End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext45 mult8Window (by decide +kernel)

#print axioms mult8Window
#print axioms verifiedThroughMult8
end Erdos287
