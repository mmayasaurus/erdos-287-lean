import AffineSharedGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def affine93Pool : Finset ℕ := Finset.Icc 12 93 \ {14,19,26,35,42,48,53,65,84,90}
def affine93Row : Finset ℕ := {22,33,44,55,66,77,88}

theorem affine93_ordinary_nonempty : (affineMenu ∅ affine93Pool affine93Row).card=13 := by decide +kernel
theorem affine93_ordinary_gap :
    ∀ i∈Finset.Ico 12 93, i∈affineAllowed ∅ affine93Pool affine93Row ∨ i+1∈affineAllowed ∅ affine93Pool affine93Row := by decide +kernel
theorem affine93_gap_anchors :
    gapRequired affine93Pool 12 93={12,13,15,18,20,25,27,34,36,41,43,47,49,52,54,64,66,83,85,89,91,93} := by decide +kernel
theorem affine93_residual_empty :
    affineMenu (gapRequired affine93Pool 12 93) affine93Pool affine93Row=∅ := by
  rw [affine93_gap_anchors]
  decide +kernel
theorem affine93_exclusion (S:Finset ℕ) (hS:S⊆affine93Pool) (hs:gridMass S=1)
    (hg:gapSafe S 12 93) : False := by
  have hF := gap_required_safe S affine93Pool 12 93 hS hg
  have hm := affine_menu_safe S _ affine93Pool affine93Row hF hS hs
  rw [affine93_residual_empty] at hm
  exact Finset.notMem_empty _ hm
#print axioms affine93_exclusion
#print axioms affine93_ordinary_gap
end Erdos287
