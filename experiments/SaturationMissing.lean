module
public import RequestBitsetIff
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000
-- Explicitly certify an absent residue at n=21 (weights cleared by A).
theorem optional21_missing619 :
    (requestBits 22273 232792560 [] (List.range' 1 21)).testBit 619 = false := by decide +kernel
theorem no_optional21_sum619 :
    ¬ ∃ ks : List Nat, ks.Sublist (List.range' 1 21) ∧
      (ks.map (fun k => 232792560/k)).sum % 22273 = 619 := by
  intro h
  obtain ⟨ks,hs,he⟩ := h
  have hb := requestBits_complete 22273 232792560 (by decide) [] _ ks (by decide +kernel) hs (by simp)
  rw [he,optional21_missing619] at hb
  contradiction
#print axioms no_optional21_sum619
end Erdos287
