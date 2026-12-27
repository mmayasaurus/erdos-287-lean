import WeightedContactSieveThreshold
open scoped BigOperators
namespace Erdos287

/-- If a relaxed bounded-occupancy test accepts all independent
contact configurations, the periodic strip remains a witness
against improving the contact-only density threshold. -/
theorem bounded_occupancy_contact_barrier {I:Type*} [DecidableEq I]
    (J:Finset I) (P d:ℕ) (w:I→ℚ) (x:I→ℕ)
    (hP:0<P) (hd:0<d) (hDP:d≤P) (b:ℚ)
    (hW:0<∑ i∈J,w i)
    (Accept:Finset I→Prop)
    (hind:∀ S⊆J,(∀ i∈S,∀ j∈S,x i≤x j→x j-x i<d∨P-d<x j-x i)→Accept S)
    (hforce:∀ S⊆J,Accept S→(∑ i∈S,w i)<b/2*(∑ i∈J,w i)) :
    2*(d:ℚ)<b*P := by
  apply weighted_contact_threshold J P d w x hP hd hDP b hW
  intro S hS hG
  exact hforce S hS (hind S hS hG)

#print axioms bounded_occupancy_contact_barrier
end Erdos287
