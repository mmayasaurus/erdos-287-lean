import CompactSupportedGrid
import CompactCarryFailureFixture
open scoped BigOperators
namespace Erdos287
open CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Actual rows can use inverse residues instead of a common cofactor
LCM; each later row needs one fewer bit. -/
theorem inverse_physical_four_fixture :
    digitCongruent 2 (fixtureDigits tieFourS 2 4 49566981412122608114205525)
      [8*49566981412122608114205525,4*49566981412122608114205525,2*49566981412122608114205525,49566981412122608114205525] := by
  simp only [fixtureDigits, List.range_succ, List.range_zero, List.reverse_append, List.reverse_cons, List.reverse_nil, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.singleton_append, digitCongruent]
  decide +kernel

/-- Explicit unit rescaling demonstrates the physical local grid with
only 36 bits, rather than the full common cofactor grid. -/
theorem rescaled_physical_four_fixture :
    (∑ d∈physicalRow tieFourS 2 4,15/(d/16))=8 ∧
    (∑ d∈physicalRow tieFourS 2 3,495/(d/8))=100 ∧
    (∑ d∈physicalRow tieFourS 2 2,79695/(d/4))=19818 ∧
    (∑ d∈physicalRow tieFourS 2 1,56622420855/(d/2))=11314125647 := by
  decide +kernel

#print axioms inverse_physical_four_fixture
#print axioms rescaled_physical_four_fixture
end Erdos287
