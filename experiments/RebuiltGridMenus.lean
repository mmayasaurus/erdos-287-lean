import RebuiltGridData
import RebuiltGridHigh
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rb_complete : digitComplete (rbPairs.map fun z=>(rbWeight z,1)) := by
  simp [rbPairs,rbWeight,digitComplete,digitSpan]
theorem rb_span : digitSpan (rbPairs.map fun z=>(rbWeight z,1))=10377 := by decide +kernel
theorem rb_weights : ∀ z∈rbPairs.toFinset,
    (∑ d∈rbV z,(1:ℚ)/d)-(∑ d∈rbU z,(1:ℚ)/d)=rbWeight z*(1/4324320:ℚ) := by decide +kernel
theorem rb_power : ∀ d∈rbP,boundedPrimePowers d 800 := by
  intro d hd
  have h : rbP⊆rbA := by decide +kernel
  exact rb_smooth d (h hd)
theorem rb_disjoint : (↑rbPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>rbU z∪rbV z) := by
  intro x hx y hy hne
  have h : ∀ x∈rbPairs.toFinset,∀ y∈rbPairs.toFinset,
      x≠y → Disjoint (rbU x∪rbV x) (rbU y∪rbV y) := by decide +kernel
  exact h x hx y hy hne
theorem rb_same_count : ∀ z∈rbPairs.toFinset,(rbU z).card=(rbV z).card := by decide +kernel
#print axioms rb_weights
#print axioms rb_disjoint
end Erdos287
