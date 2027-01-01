import XingVariableThresholdComparison
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Arbitrary deletions lose no more carriers than their cardinality.
A surviving carrier remains in the concrete interval and odd LCM. -/
theorem xing_carrier_deletion_supply (C D:Finset ℕ) (Y L M m p e H K:ℕ)
    (hC:K+D.card≤C.card)
    (hprop:∀ n∈C,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y) :
    K≤(C\D).card ∧
      ∀ n∈C\D,0<n∧m∣n∧p^e∣n∧n≤m*H∧L≤n∧n≤M∧n∣xingOddLCM Y := by
  have hc : C.card≤(C\D).card+D.card:=by
    have hsub:C⊆(C\D)∪D:=by
      intro n hn
      by_cases h:n∈D
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn,h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact ⟨by omega,fun n hn=>hprop n (Finset.mem_sdiff.mp hn).1⟩

#print axioms xing_carrier_deletion_supply
end Erdos287
