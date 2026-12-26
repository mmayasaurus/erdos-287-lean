import AffineGap93
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
def affine93Witness : Finset ℕ := {22,44,66}
theorem affine93_ordinary_witness : affine93Witness∈affineMenu ∅ affine93Pool affine93Row := by decide +kernel
theorem affine93_ordinary_gap_witness :
    ∀ i∈Finset.Ico 12 93, i∈((affine93Pool\affine93Row)∪affine93Witness) ∨
    i+1∈((affine93Pool\affine93Row)∪affine93Witness) := by decide +kernel
theorem affine93_row_anchor_only_passes :
    (affineMenu {66} affine93Pool affine93Row).card=6 := by decide +kernel
#print axioms affine93_ordinary_witness
#print axioms affine93_ordinary_gap_witness
#print axioms affine93_row_anchor_only_passes
end Erdos287
