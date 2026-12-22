module

public import CofactorMultiplierWindowCert
public import FrontierBatch51
public import CompactPrime

@[expose] public section


namespace Erdos287

def mult12H := (172498247:Nat)^127
def mult12N := 12*mult12H
def mult12P := mult12N+1
def mult12End := 27*mult12N/10

private theorem cp13 : IsPrimeNat 13 := ⟨by decide, no_proper_divisor_by_trial 13 4 (by decide) (by decide) (by decide +kernel)⟩

private theorem cp3 : IsPrimeNat 3 := ⟨by decide, no_proper_divisor_by_trial 3 2 (by decide) (by decide) (by decide +kernel)⟩

private theorem cp1249 : IsPrimeNat 1249 := primeNatOfCompact 1249 7 12 [2, 2, 2, 2, 2, 3, 13] (by decide) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons cp3 (PrimeFactors.cons cp13 (PrimeFactors.nil)))))))) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cp17 : IsPrimeNat 17 := ⟨by decide, no_proper_divisor_by_trial 17 5 (by decide) (by decide) (by decide +kernel)⟩

private theorem cp127399 : IsPrimeNat 127399 := primeNatOfCompact 127399 3 18 [2, 3, 17, 1249] (by decide) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons cp3 (PrimeFactors.cons cp17 (PrimeFactors.cons cp1249 (PrimeFactors.nil))))) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cp677 : IsPrimeNat 677 := ⟨by decide, no_proper_divisor_by_trial 677 27 (by decide) (by decide) (by decide +kernel)⟩

private theorem cp172498247 : IsPrimeNat 172498247 := primeNatOfCompact 172498247 5 29 [2, 677, 127399] (by decide) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons cp677 (PrimeFactors.cons cp127399 (PrimeFactors.nil)))) (by decide) (by decide +kernel) (by decide +kernel)

theorem mult12primeQ : ∀ r, r ∣ 172498247 → 1 < r → r < 172498247 → False := cp172498247.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mult12primeP : ∀ r, r ∣ mult12P → 1 < r → r < mult12P → False := by
  have prime3 : IsPrimeNat 3 := ⟨by decide, no_proper_divisor_by_trial 3 2 (by decide) (by decide) (by decide)⟩
  have factor (n : Nat) : PrimeFactors (List.replicate n 172498247) := by
    induction n with
    | zero => exact PrimeFactors.nil
    | succ n ih => exact PrimeFactors.cons ⟨by decide,mult12primeQ⟩ ih
  refine no_proper_divisor_of_factored_order mult12P 7 3500
    (2::2::3::List.replicate 127 172498247) (by decide +kernel) (by decide +kernel)
    (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo
      (PrimeFactors.cons prime3 (factor 127)))).all
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [List.mem_cons,List.mem_replicate] at hz
  have hh : z=2 ∨ z=3 ∨ z=172498247 := by omega
  rcases hh with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mult12Window : intervalExcluded mult12P mult12End := by
  apply multiplier_window_cert 172498247 126 12 mult12P 144403552893600 32 mult12End
  · decide
  · decide +kernel
  · exact mult12primeQ
  · exact mult12primeP
  · unfold mult12P mult12N mult12H
    exact congrArg (fun n : Nat => n+1) (Nat.mul_comm _ _)
  · decide +kernel
  · intro ks hm hd hc
    have hnil := live12_crt_rejects ks hm hd
    simp [hnil] at hc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verifiedThroughMult12 : intervalExcluded 2 mult12End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext51 mult12Window (by decide +kernel)

#print axioms mult12Window
#print axioms verifiedThroughMult12
end Erdos287
