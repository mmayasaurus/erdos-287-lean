import CompactCarryFailureDecoder
import CompactTiedPoleFixtures
open scoped BigOperators
namespace Erdos287
open CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A list of physical layers, on one common prime-free cofactor grid. -/
def fixtureLayer (S:Finset ℕ) (p e L:ℕ):ℕ :=
  ∑ d∈physicalRow S p e,L/(d/p^e)

def fixtureDigits (S:Finset ℕ) (p E L:ℕ):List ℕ :=
  (List.range E).reverse.map (fun j=>fixtureLayer S p (j+1) L)

/-- The four-level cancellation experiment is also decoded by the
descending carry algorithm rather than direct rational reduction. -/
theorem carry_physical_four_tie :
    firstCarryFailure 2 0 (fixtureDigits tieFourS 2 4 49566981412122608114205525)=none ∧
    carryResidualDepth 2 0 (fixtureDigits tieFourS 2 4 49566981412122608114205525)=0 := by
  decide +kernel

/-- Remove one selected even site from this arithmetic fixture.
The resulting carry fails, and the decoder counts exactly one
surviving factor of two. No gap-safe assertion for the altered list. -/
theorem carry_physical_four_perturbed :
    carryResidualDepth 2 0 (fixtureDigits (tieFourS.erase 46) 2 4 49566981412122608114205525)=1 := by
  decide +kernel
#print axioms carry_physical_four_tie
#print axioms carry_physical_four_perturbed
end Erdos287
