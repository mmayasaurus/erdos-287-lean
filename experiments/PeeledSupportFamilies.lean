import MixedZeroSupportBound
open scoped BigOperators
namespace Erdos287

/-- Sum the row-local peeled bounds without multiplying by the number
    of mixed blocks. An arbitrary family of residual rows is bounded
    by the sum of their individual two-side capacities. -/
theorem peeled_mixed_family_bound {I:Type*} [DecidableEq I]
    (rows:Finset I) (P N:I→Finset ℕ) (B:I→ℕ)
    (h:∀ r∈rows,(P r).card+(N r).card≤2*B r) :
    (rows.biUnion (fun r=>P r∪N r)).card≤2*∑ r∈rows,B r := by
  classical
  calc
    _≤∑ r∈rows,(P r∪N r).card := Finset.card_biUnion_le
    _≤∑ r∈rows,((P r).card+(N r).card) := Finset.sum_le_sum (fun r _=>Finset.card_union_le _ _)
    _≤∑ r∈rows,2*B r := Finset.sum_le_sum h
    _=_ := by rw [Finset.mul_sum]

/-- The residual core controls a cyclic component's size without
    a count of its primitive mixed blocks. The disjointness of
    row supports is not required for the upper bound. -/
theorem cyclic_site_support_budget {I:Type*} [DecidableEq I]
    (rows:Finset I) (P N:I→Finset ℕ) (B:I→ℕ) (C:Finset ℕ)
    (h:∀ r∈rows,(P r).card+(N r).card≤2*B r)
    (hC:C⊆rows.biUnion (fun r=>P r∪N r)) :
    C.card≤2*∑ r∈rows,B r :=
  (Finset.card_le_card hC).trans (peeled_mixed_family_bound rows P N B h)

#print axioms peeled_mixed_family_bound
#print axioms cyclic_site_support_budget
end Erdos287
