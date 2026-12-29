import TargetGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tg_complete : digitComplete (tgPairs.map fun z=>(tgWeight z,1)) := by
  simp [tgPairs,tgWeight,digitComplete,digitSpan]
theorem tg_span : digitSpan (tgPairs.map fun z=>(tgWeight z,1))=4524 := by decide +kernel
theorem tg_weights : ∀ z∈tgPairs.toFinset,
    (∑ d∈tgV z,(1:ℚ)/d)-(∑ d∈tgU z,(1:ℚ)/d)=tgWeight z*(1/21621600:ℚ) := by decide +kernel
theorem tg_power : ∀ d∈tgP,boundedPrimePowers d 650 := by
  intro d hd
  have h : ∀ n∈tgP,0 < n∧n ≤ 650 := by decide +kernel
  exact small_factor_power_bound d 650 (h d hd).1 (h d hd).2
theorem tg_disjoint : (↑tgPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>tgU z∪tgV z) := by
  intro x hx y hy hne
  have h : ∀ x∈tgPairs.toFinset,∀ y∈tgPairs.toFinset,
      x≠y → Disjoint (tgU x∪tgV x) (tgU y∪tgV y) := by decide +kernel
  exact h x hx y hy hne
theorem tg_same_count : ∀ z∈tgPairs.toFinset,(tgU z).card=(tgV z).card := by decide +kernel
#print axioms tg_weights
#print axioms tg_disjoint
end Erdos287
