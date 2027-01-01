import ChenResidualBlockCheck
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
def blockV:Finset ℕ:={2,3,8,24}
def blockT:Finset ℕ:={8,24}
/-- A small explicit demonstration of the barrier: all single-site
tests pass both ways, but testing the two carriers together fails. -/
theorem residual_block_fixture_single_pass:
    ∀ n∈blockV,residualGridAllowed (blockV.erase n) ∅ (1/12)∧
      residualGridAllowed blockV {n} (1/12) := by
  unfold residualGridAllowed blockV
  decide +kernel
theorem residual_block_fixture_fails:
    ∀ A∈blockT.powerset,¬residualGridAllowed (blockV\(blockT\A)) A (1/12) := by
  unfold residualGridAllowed blockV blockT
  decide +kernel
theorem residual_block_fixture_no_sum (S:Finset ℕ) (hS:S⊆blockV):
    (∑ n∈S,(1:ℚ)/n)≠1/12 := by
  intro hs
  apply residual_block_grid_excludes blockV ∅ blockT S (1/12)
    (by unfold blockV;decide) hS (Finset.empty_subset _) (by unfold blockV blockT;decide) hs
  intro A hA
  simpa using residual_block_fixture_fails A (Finset.mem_powerset.mpr hA)
#print axioms residual_block_fixture_single_pass
#print axioms residual_block_fixture_fails
#print axioms residual_block_fixture_no_sum
end
end Erdos287
