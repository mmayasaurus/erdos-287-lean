import LargeMixedPacketData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lb_complete : digitComplete (lbPairs.map fun z=>(lbWeight z,1)) := by
  simp [lbPairs,lbWeight,digitComplete,digitSpan]
theorem lb_span : digitSpan (lbPairs.map fun z=>(lbWeight z,1))=503954 := by decide +kernel
theorem lb_weights : ∀ z∈lbPairs.toFinset,
    (∑ d∈lbV z,(1:ℚ)/d)-(∑ d∈lbU z,(1:ℚ)/d)=lbWeight z*(1/43243200:ℚ) := by decide +kernel
theorem lb_power : ∀ d∈lbP,boundedPrimePowers d 1200 := by
  intro d hd
  have h : ∀ n∈lbP,0 < n∧n ≤ 1200 := by decide +kernel
  exact small_factor_power_bound d 1200 (h d hd).1 (h d hd).2
theorem lb_disjoint : (↑lbPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>lbU z∪lbV z) := by
  intro x hx y hy hne
  have h : ∀ x∈lbPairs.toFinset,∀ y∈lbPairs.toFinset,
      x≠y → Disjoint (lbU x∪lbV x) (lbU y∪lbV y) := by decide +kernel
  exact h x hx y hy hne
theorem lb_same_count : ∀ z∈lbPairs.toFinset,(lbU z).card=(lbV z).card := by decide +kernel

#print axioms lb_weights
#print axioms lb_disjoint
end Erdos287
