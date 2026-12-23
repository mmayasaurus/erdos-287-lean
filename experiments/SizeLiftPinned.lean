module
public import AllSizeClassCount
@[expose] public section
namespace Erdos287
/-- Fixed requested weights translate the sum and the cardinality
class together, and retain exact multiplicity. -/
def pinnedSizeSums (fixed free : List Nat) : List (Nat×Nat) :=
  (subsetSumSize free).map (fun x=>(fixed.sum+x.1,fixed.length+x.2))
theorem pinned_class_count (p q s c : Nat) (fixed free : List Nat) :
    ((pinnedSizeSums fixed free).filter (fun x=>x.1%p==s%p && x.2%q==c%q)).length =
    ((subsetSumSize free).filter (fun x=>(fixed.sum+x.1)%p==s%p &&
      (fixed.length+x.2)%q==c%q)).length := by
  simp [pinnedSizeSums,List.filter_map,Function.comp_def]
#print axioms pinned_class_count
end Erdos287
