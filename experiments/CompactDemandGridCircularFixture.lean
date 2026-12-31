import CompactDemandGridCircularFormula
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def circular331Centres:Finset (ZMod 331):=
  {12,29,67,82,100,104,111,153,164,208,219,261,268,272,290,305}

theorem circular331_gap_sum :
    (∑ a∈circular331Centres,circularTruncatedGap 331 circular331Centres 17 a)=210 := by
  decide +kernel

theorem circular331_union_card :
    (circular331Centres+(Finset.range 17).image (fun h:ℕ=>(h:ZMod 331))).card=210 := by
  rw [circular_gap_formula 331 circular331Centres 17 (by decide),circular331_gap_sum]

#print axioms circular331_gap_sum
#print axioms circular331_union_card
end Erdos287
