module
public import SizeClassLift
public import RowEnvelopeMixture
@[expose] public section
namespace Erdos287
def row17w : List Nat := (List.range' 4 7).map (2520/·)
def row17pairs := (subsetSumSize row17w).filter (fun x=>x.1%17==0)
-- The affine slopes use all four feasible size classes.
theorem row17_lower_line : ∀ x∈row17pairs,  301*x.2 ≤ x.1+7 := by decide +kernel
theorem row17_upper_line : ∀ x∈row17pairs, x.1≤ 417*x.2 := by decide +kernel
#print axioms row17_lower_line
#print axioms row17_upper_line
end Erdos287
